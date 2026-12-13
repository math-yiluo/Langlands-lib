import Langlands.Global.AdelicGroupLocalPoints
import Mathlib.RingTheory.LocalRing.Basic

/-! # Selecting local units from a finite adelic family -/

noncomputable section

set_option autoImplicit false

open Filter IsDedekindDomain NumberField
open scoped BigOperators

namespace Langlands.Global

variable {k : Type} [Field k] [NumberField k]

/-- Equality of all place coordinates implies equality of adeles. -/
theorem adeles_eq_of_projections {a b : Adeles k}
    (h : ∀ p : Place k, adeleProjection k p a = adeleProjection k p b) : a = b :=
  Prod.ext (funext fun w => h (.inl w)) (FiniteAdeleRing.ext _ fun v => h (.inr v))

/-- A finite family generating the unit ideal of the adele ring has a
unit obtained by selecting one member at each place. The selection is
given by the characteristic idempotents of the resulting partition. -/
theorem exists_adeleUnitSelection {ι : Type} [Fintype ι] [DecidableEq ι]
    (x a : ι → Adeles k) (h : ∑ i, a i * x i = 1) :
    ∃ e : ι → Adeles k,
      (∀ p : Place k, ∃ i : ι, ∀ j : ι,
        adeleProjection k p (e j) = if i = j then 1 else 0) ∧
      IsUnit (∑ i, e i * x i) := by
  classical
  have hnonzeroArch (v : InfinitePlace k) : ∃ i, (x i).1 v ≠ 0 := by
    by_contra! hzero
    have hv := congrArg (adeleProjection k (.inl v)) h
    simp only [map_sum, map_mul, map_one, adeleProjection_inl] at hv
    change (∑ i, (a i).1 v * (x i).1 v) = (1 : v.Completion) at hv
    simp [hzero] at hv
  have hnonzerof (v : FinitePlace k) : ∃ i, (x i).2 v ≠ 0 := by
    by_contra! hzero
    have hv := congrArg (adeleProjection k (.inr v)) h
    simp only [map_sum, map_mul, map_one, adeleProjection_inr] at hv
    change (∑ i, (a i).2 v * (x i).2 v) = (1 : FiniteCompletion k v) at hv
    simp [hzero] at hv
  let Good (v : FinitePlace k) (i : ι) :=
    (x i).2 v ≠ 0 ∧ (x i).2 v ∈ v.adicCompletionIntegers k ∧
      ((x i).2 v)⁻¹ ∈ v.adicCompletionIntegers k
  have hgood : ∀ᶠ v : FinitePlace k in cofinite, ∃ i : ι, Good v i := by
    have hint : ∀ᶠ v : FinitePlace k in cofinite,
        ∀ i, (a i).2 v ∈ v.adicCompletionIntegers k ∧ (x i).2 v ∈ v.adicCompletionIntegers k :=
      Filter.eventually_all.mpr fun i => (a i).2.2.and (x i).2.2
    filter_upwards [hint] with v hv
    let O := v.adicCompletionIntegers k
    let aO (i : ι) : O := ⟨(a i).2 v, (hv i).1⟩
    let xO (i : ι) : O := ⟨(x i).2 v, (hv i).2⟩
    have hone : ∑ i, aO i * xO i = 1 := by
      apply Subtype.ext
      change O.subtype (∑ i, aO i * xO i) = O.subtype 1
      rw [map_sum, map_one]
      simp only [map_mul]
      change (∑ i, (a i).2 v * (x i).2 v) = 1
      have hproj := congrArg (adeleProjection k (.inr v)) h
      simp only [map_sum, map_mul, map_one, adeleProjection_inr] at hproj
      exact hproj
    have hunit : IsUnit (∑ i, aO i * xO i) := hone.symm ▸ isUnit_one
    obtain ⟨i, -, hu⟩ := IsLocalRing.exists_of_isUnit_sum hunit
    obtain ⟨u, hu⟩ := ((Commute.all _ _).isUnit_mul_iff.mp hu).2
    let uF := Units.map O.subtype.toMonoidHom u
    have huF : (uF : FiniteCompletion k v) = (x i).2 v :=
      congrArg O.subtype hu
    have hInv : (↑(u⁻¹) : O).val = ((x i).2 v)⁻¹ := by
      change (↑(uF⁻¹) : FiniteCompletion k v) = _
      rw [Units.val_inv_eq_inv_val, huF]
    exact ⟨i, huF ▸ Units.ne_zero uF, (hv i).2, hInv ▸ (↑(u⁻¹) : O).property⟩
  let jArch (v : InfinitePlace k) : ι := (hnonzeroArch v).choose
  let jf (v : FinitePlace k) : ι :=
    if hv : ∃ i, Good v i then hv.choose else (hnonzerof v).choose
  have hSel (v : FinitePlace k) (hv : ∃ i, Good v i) : Good v (jf v) := by
    simpa only [jf, dite_eq_left hv] using hv.choose_spec
  have hjf (v : FinitePlace k) : (x (jf v)).2 v ≠ 0 := by
    by_cases hv : ∃ i, Good v i
    · exact (hSel v hv).1
    · simpa only [jf, dite_eq_right hv] using (hnonzerof v).choose_spec
  let e (i : ι) : Adeles k :=
    (fun v => if jArch v = i then 1 else 0,
      ⟨fun v => if jf v = i then 1 else 0, Filter.Eventually.of_forall fun v => by
        change (if jf v = i then 1 else 0) ∈ v.adicCompletionIntegers k
        split
        · exact (v.adicCompletionIntegers k).one_mem
        · exact (v.adicCompletionIntegers k).zero_mem⟩)
  let z : Adeles k :=
    (fun v => ((x (jArch v)).1 v)⁻¹,
      ⟨fun v => ((x (jf v)).2 v)⁻¹, hgood.mono fun v hv => (hSel v hv).2.2⟩)
  refine ⟨e, ?_, ?_⟩
  · intro p
    cases p with
    | inl v => exact ⟨jArch v, fun _ => rfl⟩
    | inr v => exact ⟨jf v, fun _ => rfl⟩
  · apply IsUnit.of_mul_eq_one z
    apply adeles_eq_of_projections
    intro p
    simp only [map_sum, map_mul, map_one]
    cases p with
    | inl v =>
      change (∑ i, (if jArch v = i then 1 else 0) * (x i).1 v) *
        ((x (jArch v)).1 v)⁻¹ = 1
      simp [ite_mul]
      exact mul_inv_cancel₀ (hnonzeroArch v).choose_spec
    | inr v =>
      change (∑ i, (if jf v = i then 1 else 0) * (x i).2 v) *
        ((x (jf v)).2 v)⁻¹ = 1
      simp [ite_mul, hjf v]

end Langlands.Global
