module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Uniform Upper Bound `c_t < 0.76962364 · 2^(1 - choose(t, 2))` for the Ramsey Multiplicity of Cliques (`t ≥ 6`)

This challenge file states the machine-checked uniform upper bounds on the two-colour Ramsey
multiplicity constant `c_t = multiplicity t` of the complete graph `K_t`, relative to the
independent fair-colouring benchmark `p_t = 2 / 2 ^ (t.choose 2) = 2 ^ (1 - choose(t, 2))`,
together with definition-fidelity certifications, limit existence, explicit rational construction
factors, exact `t = 12` peak characterization, and an infinite family of quantitative gains:

- **Definition-fidelity and limit-existence certifications** (stated purely over the six standard
  combinatorial definitions `Monochromatic`, `monoCount`, `Colouring`, `minimum`, `minDensity`,
  `multiplicity`):
  - `monoCount_const`: a constant two-colouring of `K_N` has `N.choose t` monochromatic `t`-cliques.
  - `minimum_three_five`: `minimum 3 5 = 0` (witnessing `R(3, 3) > 5`).
  - `multiplicity_two`: `multiplicity 2 = 1` (exact normalization on `K_2`).
  - `minimum_attained`: every `minimum t N` is attained by a symmetric two-colouring of `K_N`.
  - `minDensity_mono`: `minDensity t` is monotone nondecreasing in `N`.
  - `minDensity_le_one`: `minDensity t N ≤ 1` for all `t, N`.
  - `tendsto_minDensity`: `minDensity t N → multiplicity t` as `N → ∞`.
- **Headline uniform upper bounds** (stated purely over `multiplicity` and `Nat.choose`):
  - `multiplicity_uniform_neighbourhood`: `multiplicity t < 0.76962364 · (2 / 2 ^ (t.choose 2))`
    for all `t ≥ 6`.
  - `multiplicity_uniform`: `multiplicity t < 0.776365 · (2 / 2 ^ (t.choose 2))` for all `t ≥ 6`.
  - `multiplicity_large`: `multiplicity t < 0.760438372 · (2 / 2 ^ (t.choose 2))` for all `t ≥ 64`.
- **Explicit rational construction bounds, `t = 12` peak characterization, and infinite gain
  family**:
  - `multiplicity_le_ratio`, `multiplicity_le_neighbourhood`, `multiplicity_le_combined`:
    bridges from `multiplicity t` to `ratio (t - 1)`, `neighbourhoodRatio t k`, and
    `combinedRatio t`.
  - `ratio_le_peak`, `ratio_peak`: exact rational maximum of `ratio n` over `n ≥ 5` at `n = 11`
    (`t = 12`).
  - `combined_peak`, `combined_lt_peak`: unique maximum of `combinedRatio t` over `t ≥ 6` at
    `t = 12`, strictly between `0.769` and `0.76962364`.
  - `neighbourhood_gain`: for every `t ≥ 10` with `t % 8 ∈ {2, 3, 4}`,
    `neighbourhoodRatio t t + d (t / 2) / 3 < ratio (t - 1)`.

## Scope and definition notes

- `Colouring N` models undirected two-colourings of `K_N` as symmetric functions
  `E : Fin N → Fin N → Bool`; diagonal entries `E i i` are ignored by `Monochromatic` (`i ≠ j`).
- `minDensity t N = (minimum t N : ℝ) / N.choose t` evaluates to `0 / 0 = 0` for `N < t`; this
  preserves monotonicity (`minDensity_mono`) and does not affect the limit `multiplicity t`.
- The headline bounds in `multiplicity_uniform_neighbourhood`, `multiplicity_uniform`, and
  `multiplicity_large` use only the six standard combinatorial definitions and do not mention any
  rational recursion symbol.
- Scope boundary: these are uniform upper bounds across all `t ≥ 6` (and `t ≥ 64`). Sharper
  individual upper bounds are known for fixed small cliques (such as `K_5` and `K_6`), and exact
  values of `c_t` for `t ≥ 4` (as well as whether `c_t / p_t → 0` as `t → ∞`) remain open.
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

/-! ### Definition-Fidelity and Limit-Existence Theorems -/

/-- Every constant two-colouring of `K_N` makes all `N.choose t` subsets of size `t`
monochromatic. -/
theorem monoCount_const (N t : ℕ) (b : Bool) :
    monoCount (fun _ _ : Fin N => b) t = N.choose t := by
  sorry

/-- The 5-cycle two-colouring of `K_5` has no monochromatic triangle, so `minimum 3 5 = 0`. -/
theorem minimum_three_five : minimum 3 5 = 0 := by
  sorry

/-- Exact normalization on edges (`K_2`): every 2-element subset is monochromatic, so
`multiplicity 2 = 1`. -/
theorem multiplicity_two : multiplicity 2 = 1 := by
  sorry

/-- For every `t` and `N`, there exists a symmetric two-colouring of `K_N` attaining
`minimum t N`. -/
theorem minimum_attained (t N : ℕ) :
    ∃ E : Colouring N, monoCount E.val t = minimum t N := by
  sorry

/-- The minimum monochromatic `t`-clique density `minDensity t N` is monotone nondecreasing in
the number of vertices `N`. -/
theorem minDensity_mono (t : ℕ) : Monotone (minDensity t) := by
  sorry

/-- The minimum monochromatic `t`-clique density `minDensity t N` is at most `1`. -/
theorem minDensity_le_one (t N : ℕ) : minDensity t N ≤ 1 := by
  sorry

/-- The limit of `minDensity t N` as `N → ∞` exists and equals `multiplicity t`. -/
theorem tendsto_minDensity (t : ℕ) :
    Tendsto (minDensity t) atTop (𝓝 (multiplicity t)) := by
  sorry

/-! ### Headline Uniform Upper Bounds on `multiplicity t` -/

/-- **Main Theorem (Uniform Upper Bound for `t ≥ 6`)**:
For every `t ≥ 6`, the two-colour Ramsey multiplicity constant `multiplicity t` is strictly less
than `0.76962364` times the independent fair-colouring benchmark `2 / 2 ^ (t.choose 2)`. -/
theorem multiplicity_uniform_neighbourhood (t : ℕ) (ht : 6 ≤ t) :
    multiplicity t < 76962364 / 100000000 * (2 / 2 ^ (t.choose 2)) := by
  sorry

/-- **Full-Space Uniform Upper Bound (`t ≥ 6`)**:
For every `t ≥ 6`, `multiplicity t` is strictly less than `0.776365` times the fair-colouring
benchmark `2 / 2 ^ (t.choose 2)`. -/
theorem multiplicity_uniform (t : ℕ) (ht : 6 ≤ t) :
    multiplicity t < 776365 / 1000000 * (2 / 2 ^ (t.choose 2)) := by
  sorry

/-- **Large-Clique Uniform Upper Bound (`t ≥ 64`)**:
For every `t ≥ 64`, `multiplicity t` is strictly less than `0.760438372` times the fair-colouring
benchmark `2 / 2 ^ (t.choose 2)`. -/
theorem multiplicity_large (t : ℕ) (ht : 64 ≤ t) :
    multiplicity t < 760438372 / 1000000000 * (2 / 2 ^ (t.choose 2)) := by
  sorry

/-! ### Construction Bridges, `t = 12` Peak Characterization, and Infinite Gain Family -/

/-- Upper bound on `multiplicity (n + 1)` via the full-space factor `ratio n` for all `n ≥ 1`. -/
theorem multiplicity_le_ratio (n : ℕ) (hn : 1 ≤ n) :
    multiplicity (n + 1) ≤ (ratio n : ℝ) * (2 / 2 ^ ((n + 1).choose 2)) := by
  sorry

/-- Upper bound on `multiplicity t` via the punctured-neighbourhood factor
`neighbourhoodRatio t k` for all `t ≥ 2` and `k ≥ 2`. -/
theorem multiplicity_le_neighbourhood (t k : ℕ) (ht : 2 ≤ t) (hk : 2 ≤ k) :
    multiplicity t ≤ (neighbourhoodRatio t k : ℝ) * (2 / 2 ^ (t.choose 2)) := by
  sorry

/-- Upper bound on `multiplicity t` via `combinedRatio t` for all `t ≥ 2`. -/
theorem multiplicity_le_combined (t : ℕ) (ht : 2 ≤ t) :
    multiplicity t ≤ (combinedRatio t : ℝ) * (2 / 2 ^ (t.choose 2)) := by
  sorry

/-- Over all `n ≥ 5` (`t ≥ 6`), the full-space factor `ratio n` is maximized at `n = 11`
(`t = 12`). -/
theorem ratio_le_peak (n : ℕ) (hn : 5 ≤ n) : ratio n ≤ ratio 11 := by
  sorry

/-- Exact rational value of the full-space peak factor `ratio 11` (`t = 12`). -/
theorem ratio_peak :
    ratio 11 = 1922185718573554914036055405 / 2475880078570760549798248448 := by
  sorry

/-- At `t = 12`, `combinedRatio 12` equals `neighbourhoodRatio 12 12` and lies strictly between
`0.769` and `0.76962364`. -/
theorem combined_peak :
    combinedRatio 12 = neighbourhoodRatio 12 12 ∧
    769 / 1000 < combinedRatio 12 ∧ combinedRatio 12 < 76962364 / 100000000 := by
  sorry

/-- Over all `t ≥ 6`, `combinedRatio t` attains its strict maximum uniquely at `t = 12`. -/
theorem combined_lt_peak (t : ℕ) (ht : 6 ≤ t) (hne : t ≠ 12) :
    combinedRatio t < combinedRatio 12 := by
  sorry

/-- For every `t ≥ 10` congruent to `2`, `3`, or `4` modulo `8`, `neighbourhoodRatio t t`
improves on `ratio (t - 1)` by more than `d (t / 2) / 3 = 2^(-⌊t/2⌋) / 3`. -/
theorem neighbourhood_gain (t : ℕ) (ht : 10 ≤ t) (hc : 2 ≤ t % 8 ∧ t % 8 ≤ 4) :
    neighbourhoodRatio t t + d (t / 2) / 3 < ratio (t - 1) := by
  sorry

end RamseyMultiplicity
