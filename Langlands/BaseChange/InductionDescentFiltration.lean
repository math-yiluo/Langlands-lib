import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-! # The linear algebra of descent on a finite induction filtration -/

noncomputable section

namespace Langlands.BaseChange.InductionDescent

open scoped Pointwise

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The span of the pieces at the indicated depth and all greater depths. -/
def filtration (P : I → Submodule K V) (depth : I → ℕ) (k : ℕ) : Submodule K V :=
  ⨆ i : I, ⨆ _ : k ≤ depth i, P i

theorem le_filtration (P : I → Submodule K V) (depth : I → ℕ) {k : ℕ} {i : I}
    (hi : k ≤ depth i) : P i ≤ filtration P depth k :=
  le_iSup_of_le i (le_iSup (fun _ : k ≤ depth i => P i) hi)

theorem filtration_antitone (P : I → Submodule K V) (depth : I → ℕ) :
    Antitone (filtration P depth) := by
  intro k l hkl
  exact iSup_le fun i => iSup_le fun hi => le_filtration P depth (hkl.trans hi)

/-- If each operator acts by a scalar on each generating piece modulo deeper pieces,
with nonzero scalar on its own piece, then multiplicative closure of the linear span
of the operators puts the identity in that span. -/
theorem exists_identity_expansion [Finite I]
    (P : I → Submodule K V) (depth : I → ℕ) (bound : ℕ)
    (hbound : ∀ i, depth i < bound) (hgen : filtration P depth 0 = ⊤)
    (T : I → Module.End K V) (a : I → I → K) (ha : ∀ i, a i i ≠ 0)
    (hscalar : ∀ i j x, x ∈ P j → T i x - a i j • x ∈ filtration P depth (depth j + 1))
    (hcomp : ∀ i j, T i * T j ∈ Submodule.span K (Set.range T)) :
    ∃ c : I →₀ K, (1 : Module.End K V) = c.sum fun i b => b • T i := by
  classical
  let := Fintype.ofFinite I
  let F := filtration P depth
  let S (i : I) : Module.End K V := 1 - (a i i)⁻¹ • T i
  let b (i j : I) := 1 - (a i i)⁻¹ * a i j
  have hS (i j : I) {x : V} (hx : x ∈ P j) : S i x - b i j • x ∈ F (depth j + 1) := by
    have hscaled := (F (depth j + 1)).smul_mem (-(a i i)⁻¹) (hscalar i j x hx)
    convert hscaled using 1
    simp only [S, b, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    module
  have hstay (i : I) (k : ℕ) : F k ≤ (F k).comap (S i) := by
    apply iSup_le
    intro j
    apply iSup_le
    intro hj x hx
    have herror := filtration_antitone P depth (Nat.le_succ_of_le hj) (hS i j hx)
    have hterm := (F k).smul_mem (b i j) (le_filtration P depth hj hx)
    change S i x ∈ F k
    simpa only [sub_add_cancel] using (F k).add_mem herror hterm
  have hpart (i j : I) : P j ⊔ F (depth j + 1) ≤
      (P j ⊔ F (depth j + 1)).comap (S i) := by
    apply sup_le
    · intro x hx
      let Q := P j ⊔ F (depth j + 1)
      have he : S i x - b i j • x ∈ Q :=
        (show F (depth j + 1) ≤ Q from le_sup_right) (hS i j hx)
      have ht : b i j • x ∈ Q := (show P j ≤ Q from le_sup_left) ((P j).smul_mem _ hx)
      change S i x ∈ Q
      simpa only [sub_add_cancel] using Q.add_mem he ht
    · intro x hx
      exact (show F (depth j + 1) ≤ P j ⊔ F (depth j + 1) from le_sup_right) (hstay i _ hx)
  have hkill (j : I) : P j ⊔ F (depth j + 1) ≤ (F (depth j + 1)).comap (S j) := by
    apply sup_le
    · intro x hx
      have hb : b j j = 0 := by simp [b, ha j]
      change S j x ∈ F (depth j + 1)
      simpa only [hb, zero_smul, sub_zero] using hS j j hx
    · exact hstay j _
  have hlistStay (j : I) (l : List I) {x : V} (hx : x ∈ P j ⊔ F (depth j + 1)) :
      (l.map S).prod x ∈ P j ⊔ F (depth j + 1) := by
    induction l with
    | nil => exact hx
    | cons i l ih => exact hpart i j ih
  have hlistKill (j : I) (l : List I) (hj : j ∈ l) {x : V}
      (hx : x ∈ P j ⊔ F (depth j + 1)) : (l.map S).prod x ∈ F (depth j + 1) := by
    induction l with
    | nil => simp at hj
    | cons i l ih =>
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hkill j (hlistStay j l hx)
      · exact hstay i _ (ih hj)
  let all := (Finset.univ : Finset I).toList
  let A := (all.map S).prod
  have hdeepen (k : ℕ) : F k ≤ (F (k + 1)).comap A := by
    apply iSup_le
    intro j
    apply iSup_le
    intro hj x hx
    have hmem : j ∈ all := Finset.mem_toList.mpr (Finset.mem_univ j)
    have hpartMem : x ∈ P j ⊔ F (depth j + 1) :=
      (show P j ≤ P j ⊔ F (depth j + 1) from le_sup_left) hx
    exact filtration_antitone P depth (Nat.succ_le_succ hj) (hlistKill j all hmem hpartMem)
  have hpower (k : ℕ) (x : V) : (A ^ k) x ∈ F k := by
    induction k with
    | zero =>
      change x ∈ filtration P depth 0
      rw [hgen]
      exact Submodule.mem_top
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hdeepen k ih
  have hbot : F bound = ⊥ := by
    apply le_antisymm _ bot_le
    exact iSup_le fun j => iSup_le fun hj => (not_le_of_gt (hbound j) hj).elim
  have hzero : A ^ bound = 0 := by
    apply LinearMap.ext
    intro x
    have hx := hpower bound x
    rwa [hbot, Submodule.mem_bot] at hx
  let W := Submodule.span K (Set.range T)
  have hmul : W * W ≤ W := by
    change Submodule.span K (Set.range T) * Submodule.span K (Set.range T) ≤ W
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact hcomp i j
  have hsub {p q : Module.End K V} (hp : 1 - p ∈ W) (hq : 1 - q ∈ W) :
      1 - p * q ∈ W := by
    rw [show 1 - p * q = (1 - p) + (1 - q) - (1 - p) * (1 - q) by noncomm_ring]
    exact W.sub_mem (W.add_mem hp hq) (hmul (Submodule.mul_mem_mul hp hq))
  have hlist (l : List I) : 1 - (l.map S).prod ∈ W := by
    induction l with
    | nil => simpa only [List.map_nil, List.prod_nil, sub_self] using W.zero_mem
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons]
      apply hsub _ ih
      have hi : T i ∈ W := Submodule.subset_span (Set.mem_range_self i)
      simpa only [S, sub_sub_cancel] using W.smul_mem ((a i i)⁻¹) hi
  have hmem (k : ℕ) : 1 - A ^ k ∈ W := by
    induction k with
    | zero => simpa only [pow_zero, sub_self] using W.zero_mem
    | succ k ih => rw [pow_succ']; exact hsub (hlist all) ih
  have hone : (1 : Module.End K V) ∈ W := by simpa only [hzero, sub_zero] using hmem bound
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hone
  exact ⟨c, hc.symm⟩

end Langlands.BaseChange.InductionDescent
