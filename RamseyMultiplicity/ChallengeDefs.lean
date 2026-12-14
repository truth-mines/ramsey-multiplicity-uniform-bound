module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Shared Definitions for the Uniform Ramsey Multiplicity Upper Bound

This module mirrors the imports and public definitions of `Challenge.lean` byte-for-byte
so that `Solution.lean` proves declarations with definitionally identical types
while keeping `Challenge.lean` free of project-local imports.
-/

@[expose] public section

namespace RamseyMultiplicity

open Finset Filter Topology

/-! ### Standard Two-Colour Ramsey Multiplicity Definitions -/

/-- A subset `s` of vertices in `Fin N` is monochromatic under an edge colouring `E` if all
unordered pairs of distinct vertices in `s` receive the same colour. -/
def Monochromatic {N : ℕ} (E : Fin N → Fin N → Bool) (s : Finset (Fin N)) : Prop :=
  ∃ b : Bool, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E i j = b

open scoped Classical in
/-- Number of monochromatic `t`-element subsets of `Fin N` under an edge colouring `E`. -/
noncomputable def monoCount {N : ℕ} (E : Fin N → Fin N → Bool) (t : ℕ) : ℕ :=
  ((univ.powersetCard t).filter (Monochromatic E)).card

/-- Symmetric two-colouring of the edges of the complete graph `K_N` (diagonal values are
ignored by `Monochromatic`). -/
abbrev Colouring (N : ℕ) :=
  {E : Fin N → Fin N → Bool // ∀ i j, E i j = E j i}

/-- Minimum number of monochromatic `t`-cliques over all two-colourings of `K_N`. -/
noncomputable def minimum (t N : ℕ) : ℕ :=
  ⨅ E : Colouring N, monoCount E.val t

/-- Minimum proportion of monochromatic `t`-cliques in `K_N`, totalized as `0 / 0 = 0` for
`N < t`. -/
noncomputable def minDensity (t N : ℕ) : ℝ :=
  (minimum t N : ℝ) / N.choose t

/-- Two-colour Ramsey multiplicity constant `c_t` of `K_t`, defined as `⨆ N, minDensity t N`
and certified by `tendsto_minDensity` to equal `lim_{N → ∞} minDensity t N`. -/
noncomputable def multiplicity (t : ℕ) : ℝ :=
  ⨆ N, minDensity t N

/-! ### Explicit Rational Construction Factors -/

/-- Dyadic scale parameter `2⁻ⁿ`. -/
def d (n : ℕ) : ℚ := (1 / 2 : ℚ) ^ n

/-- Normalized red clique recursion for binary quadratic colourings. -/
def red : ℕ → ℚ → ℚ
  | 0, _ => 1
  | n + 1, g => 2 ^ (n + 1) * g * g * red n g + (1 + g - 2 * g * g) * red n (2 * g)

/-- Two-step pair factor in the blue clique recursion. -/
def pairs (h g : ℚ) : ℚ := (1 + h * g) * (1 + (h - 1) * g) - (1 + h) * g * g

/-- Normalized blue clique recursion for binary quadratic colourings. -/
def blue : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 1
  | 1, h, g => 1 + h * g
  | n + 2, h, g => pairs h g * blue n (-h) (2 * h * g)

/-- Expected monochromatic `K_{n+1}` density of the full-space elliptic quadratic colouring in
dimension `2n`, divided by the fair random benchmark `2 / 2 ^ ((n + 1).choose 2)`. -/
def ratio (n : ℕ) : ℚ := (red n (-d n) + blue n (-1) (-d n)) / 2

/-- Normalized red clique recursion on nonzero positive vectors, tracking the ambient mass `u`
of the origin. -/
def puncturedRed : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 1
  | n + 1, g, u =>
      2 ^ (n + 1) * (g * g - u) * puncturedRed n g u +
      (1 + g - 2 * g * g) * puncturedRed n (2 * g) (2 * u)

/-- Twice the ambient proportion of nonzero singular vectors in elliptic dimension `2k`. -/
def neighbourhoodMass (k : ℕ) : ℚ := 1 - d k - 2 * (d k * d k)

/-- Normalized monochromatic `K_t` density factor for uniform sampling from nonzero positive
vectors in elliptic dimension `2k`, relative to `2 / 2 ^ (t.choose 2)`. -/
def neighbourhoodRatio (t k : ℕ) : ℚ :=
  (puncturedRed t (-d k) (d k * d k) + blue t 1 (-d k)) / (2 * neighbourhoodMass k ^ t)

/-- Smaller of the full-space factor `ratio (t - 1)` and the punctured-neighbourhood factor
`neighbourhoodRatio t t`. -/
def combinedRatio (t : ℕ) : ℚ := min (ratio (t - 1)) (neighbourhoodRatio t t)

end RamseyMultiplicity
