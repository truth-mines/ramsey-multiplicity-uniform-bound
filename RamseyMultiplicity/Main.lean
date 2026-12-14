module

public import RamseyMultiplicity.BlueBound
public import RamseyMultiplicity.Limit

/-!
# Full-space uniform upper bounds for the Ramsey multiplicity of cliques

Write `c_t` for the limiting minimum proportion of monochromatic `t`-subsets
in a two-colouring of the complete graph (`multiplicity t`, certified by
`tendsto_minDensity`). This module establishes:

* `multiplicity_le_ratio`: upper bound via `ratio n` for all `n ≥ 1`.
* `multiplicity_uniform`: `c_t < 0.776365 · 2 / 2 ^ choose(t, 2)` for every `t ≥ 6`.
* `multiplicity_large`: `c_t < 0.760438372 · 2 / 2 ^ choose(t, 2)` for every `t ≥ 64`.
-/

@[expose] public section

namespace RamseyMultiplicity

/-- An explicit factor relative to the random benchmark, valid at every order. -/
theorem ratio_colouring (n N : ℕ) (hn : 1 ≤ n) :
    ∃ E : Fin N → Fin N → Bool, (∀ i j, E i j = E j i) ∧
      (2:ℚ)^((n+1).choose 2) * monoCount E (n+1) ≤ 2 * ratio n * N.choose (n+1) := by
  obtain ⟨V, A, F, Q, _, H⟩ := exists_quad n hn
  obtain ⟨E, hE, h⟩ := exists_colouring Q (n+1) N (by omega)
  refine ⟨E, hE, ?_⟩
  have hg : -d n ≠ 0 := neg_ne_zero.mpr (d_pos n).ne'
  rw [H.root_count, H.root_count, H.red_count n hg, H.blue_count n (.inr rfl) hg] at h
  unfold ratio
  linarith

theorem multiplicity_le_ratio (n : ℕ) (hn : 1 ≤ n) :
    multiplicity (n+1) ≤ (ratio n : ℝ) * (2 / 2^((n+1).choose 2)) := by
  have hh (N : ℕ) : (2:ℝ)^((n+1).choose 2) * minimum (n+1) N ≤
      2 * (ratio n : ℝ) * N.choose (n+1) := by
    obtain ⟨E,hs,h⟩ := ratio_colouring n N hn
    have hc : (minimum (n+1) N : ℝ) ≤ monoCount E (n+1) := by
      exact_mod_cast minimum_le (n+1) ⟨E,hs⟩
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (by exact_mod_cast h)
  apply ciSup_le
  intro N
  apply (minDensity_mono (n+1) (le_max_left N (n+1))).trans
  let M := max N (n+1)
  have hc : 0 < (M.choose (n+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_max_right N (n+1))
  unfold minDensity
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hc (by positivity)).mpr
  linarith [hh M]

/-- Uniform two-colour Ramsey multiplicity bound relative to independent fair edges. -/
theorem multiplicity_uniform (t : ℕ) (ht : 6 ≤ t) :
    multiplicity t < 776365 / 1000000 * (2 / 2^(t.choose 2)) := by
  obtain _|n := t
  · omega
  apply lt_of_le_of_lt (multiplicity_le_ratio n (by omega))
  apply mul_lt_mul_of_pos_right _ (by positivity)
  have h := (Rat.cast_lt (K := ℝ)).mpr (ratio_uniform n (by omega))
  push_cast at h
  exact h

/-- Sharper uniform bound for all cliques of size at least 64. -/
theorem multiplicity_large (t : ℕ) (ht : 64 ≤ t) :
    multiplicity t < 760438372 / 1000000000 * (2 / 2^(t.choose 2)) := by
  obtain _|n := t
  · omega
  apply lt_of_le_of_lt (multiplicity_le_ratio n (by omega))
  apply mul_lt_mul_of_pos_right _ (by positivity)
  have h := (Rat.cast_lt (K := ℝ)).mpr (ratio_large n (by omega))
  push_cast at h
  exact h

end RamseyMultiplicity
