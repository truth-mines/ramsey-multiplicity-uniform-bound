module

public import RamseyMultiplicity.Sampling
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The two-colour Ramsey multiplicity constant

Deleting one vertex and averaging proves monotonicity of the minimum
density. This identifies the supremum used below with the usual limit.
-/

@[expose] public section

namespace RamseyMultiplicity

open Finset Filter Topology
variable {N : ℕ}

instance (N : ℕ) : Nonempty (Colouring N) := ⟨⟨fun _ _ => true, fun _ _ => rfl⟩⟩

theorem minimum_le (t : ℕ) (E : Colouring N) : minimum t N ≤ monoCount E.val t :=
  ciInf_le (OrderBot.bddBelow _) E

theorem minimum_attained (t N : ℕ) :
    ∃ E : Colouring N, monoCount E.val t = minimum t N :=
  Nat.sInf_mem (Set.range_nonempty (fun E : Colouring N => monoCount E.val t))

theorem minimum_le_choose (t N : ℕ) : minimum t N ≤ N.choose t := by
  classical
  obtain ⟨E,h⟩ := minimum_attained t N
  rw [← h, monoCount]
  exact (card_filter_le _ _).trans (by simp)

def delete (E : Colouring (N+1)) (v : Fin (N+1)) : Colouring N :=
  ⟨fun i j => E.val (v.succAbove i) (v.succAbove j), fun _ _ => E.property _ _⟩

open scoped Classical in
theorem deletion_bound (E : Colouring (N+1)) (v : Fin (N+1)) (t : ℕ) :
    minimum t N ≤ ((univ.powersetCard t).filter
      (fun s => Monochromatic E.val s ∧ v ∉ s)).card := by
  classical
  let e : Fin N ↪ Fin (N+1) := ⟨v.succAbove, Fin.succAbove_right_injective⟩
  apply (minimum_le t (delete E v)).trans
  unfold monoCount
  apply card_le_card_of_injOn (Finset.map e) _ (map_injective e).injOn
  intro s hs
  obtain ⟨hs, b, hb⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
    by rw [card_map, (mem_powersetCard.mp hs).2]⟩, ⟨b, ?_⟩, ?_⟩
  · intro i hi j hj hij
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    obtain ⟨d,hd,rfl⟩ := mem_map.mp hj
    exact hb a ha d hd (fun h => hij (congrArg e h))
  · intro hv
    obtain ⟨a,_,h⟩ := mem_map.mp hv
    exact v.succAbove_ne a h

theorem minimum_step (t N : ℕ) :
    (N+1) * minimum t N ≤ minimum t (N+1) * (N+1-t) := by
  classical
  obtain ⟨E,hE⟩ := minimum_attained t (N+1)
  let S := (univ.powersetCard t).filter (Monochromatic E.val)
  calc
    _ = ∑ _v : Fin (N+1), minimum t N := by simp
    _ ≤ ∑ v : Fin (N+1), ∑ s ∈ S, if v ∉ s then 1 else 0 := by
      apply sum_le_sum
      intro v _
      rw [sum_boole]
      unfold S
      rw [filter_filter]
      exact deletion_bound E v t
    _ = ∑ _s ∈ S, (N+1-t) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s hs
      have h := (mem_powersetCard.mp (mem_filter.mp hs).1).2
      rw [sum_boole, show (univ.filter fun v => v ∉ s) = sᶜ by ext; simp, card_compl, h]
      simp
    _ = _ := by
      have he : S.card = minimum t (N+1) := hE
      rw [sum_const, smul_eq_mul, he]

theorem minDensity_mono (t : ℕ) : Monotone (minDensity t) := by
  apply monotone_nat_of_le_succ
  intro N
  unfold minDensity
  by_cases ht : t ≤ N
  · have hc : minimum t N * (N+1).choose t ≤ minimum t (N+1) * N.choose t := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < N+1-t by omega)
      rw [mul_assoc, ← Nat.choose_mul_succ_eq]
      have h := Nat.mul_le_mul_right (N.choose t) (minimum_step t N)
      convert h using 1 <;> ring
    exact (div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos ht)
      (by exact_mod_cast Nat.choose_pos (ht.trans (Nat.le_succ N)))).mpr (by exact_mod_cast hc)
  · rw [Nat.choose_eq_zero_of_lt (by omega : N < t), Nat.cast_zero, div_zero]
    positivity

theorem minDensity_le_one (t N : ℕ) : minDensity t N ≤ 1 := by
  unfold minDensity
  by_cases ht : t ≤ N
  · exact (div_le_one (by exact_mod_cast Nat.choose_pos ht)).mpr
      (by exact_mod_cast minimum_le_choose t N)
  · simp [Nat.choose_eq_zero_of_lt (by omega : N < t)]

theorem tendsto_minDensity (t : ℕ) :
    Tendsto (minDensity t) atTop (𝓝 (multiplicity t)) := by
  apply tendsto_atTop_ciSup (minDensity_mono t)
  exact ⟨1, Set.forall_mem_range.mpr (minDensity_le_one t)⟩

/-- Every constant two-colouring of `K_N` makes all `N.choose t` subsets of size `t`
monochromatic. -/
theorem monoCount_const (N t : ℕ) (b : Bool) :
    monoCount (fun _ _ : Fin N => b) t = N.choose t := by
  classical
  have hmono : ∀ s : Finset (Fin N), Monochromatic (fun _ _ : Fin N => b) s :=
    fun _ => ⟨b, fun _ _ _ _ _ => rfl⟩
  simp [monoCount, hmono]

/-- The 5-cycle two-colouring of `K_5` has no monochromatic triangle, so `minimum 3 5 = 0`. -/
theorem minimum_three_five : minimum 3 5 = 0 := by
  let E : Colouring 5 :=
    ⟨fun i j => decide ((i.val + 5 - j.val) % 5 = 1 ∨ (j.val + 5 - i.val) % 5 = 1),
      fun i j => by simp [or_comm]⟩
  have hzero : monoCount E.val 3 = 0 := by
    classical
    rw [monoCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    have hdec : ∀ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
        ¬ ∃ b : Bool, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E.val i j = b := by
      decide
    exact fun s hs => hdec s hs
  exact Nat.eq_zero_of_le_zero ((minimum_le 3 E).trans_eq hzero)

/-- Exact normalization on edges (`K_2`): every 2-element subset is monochromatic, so
`multiplicity 2 = 1`. -/
theorem multiplicity_two : multiplicity 2 = 1 := by
  have hmono2 : ∀ (N : ℕ) (E : Colouring N), monoCount E.val 2 = N.choose 2 := by
    intro N E
    classical
    have hpred : ∀ s ∈ (univ : Finset (Fin N)).powersetCard 2, Monochromatic E.val s := by
      intro s hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp hs).2
      refine ⟨E.val a b, ?_⟩
      intro i hi j hj hij
      simp only [mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hij rfl).elim
      · rfl
      · exact E.property i j
      · exact (hij rfl).elim
    rw [monoCount, Finset.filter_eq_self.mpr hpred, card_powersetCard, card_univ, Fintype.card_fin]
  have hmin2 : minimum 2 2 = 1 := by
    obtain ⟨E, hE⟩ := minimum_attained 2 2
    rw [← hE, hmono2 2 E]
    norm_num
  have hdens2 : minDensity 2 2 = 1 := by
    unfold minDensity
    rw [hmin2]
    norm_num
  apply le_antisymm
  · exact ciSup_le (minDensity_le_one 2)
  · rw [← hdens2]
    exact le_ciSup ⟨1, Set.forall_mem_range.mpr (minDensity_le_one 2)⟩ 2

end RamseyMultiplicity
