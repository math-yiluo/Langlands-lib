import Langlands.Analysis.CoefficientJetMaps
import Langlands.Representation.Archimedean.HigherJetClosedRange
import Mathlib.Algebra.BigOperators.Fin

/-! # Closed coefficient-jet images from a finite inverse pole -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean.CoefficientJetClosedRange

open Langlands.Analysis.CoefficientJetMaps HigherJetClosedRange

universe u v

section Truncation

variable {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

private def truncate (m k : ℕ) : (Fin (m + k) → E) →L[ℂ] (Fin m → E) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd k i)

private def extendZero (m k : ℕ) : (Fin m → E) →L[ℂ] (Fin (m + k) → E) :=
  ContinuousLinearMap.pi fun i =>
    if h : i.val < m then ContinuousLinearMap.proj (R := ℂ) (⟨i.val, h⟩ : Fin m) else 0

private theorem extendZero_rightInverse (m k : ℕ) :
    Function.RightInverse (extendZero (E := E) m k) (truncate m k) := by
  intro x
  funext i
  change extendZero m k x (Fin.castAdd k i) = x i
  have hi : (Fin.castAdd k i).val < m := i.isLt
  simp only [extendZero, ContinuousLinearMap.pi_apply, dite_eq_left hi, ContinuousLinearMap.proj_apply]
  exact congrArg x (Fin.ext rfl)

private theorem truncate_jetMap {F : Type v} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] [ContinuousAdd F]
    (T : ℕ → E →L[ℂ] F) (m k : ℕ) (x : Fin (m + k) → E) :
    truncate m k (jetMap (m + k) T x) = jetMap m T (truncate m k x) := by
  funext i
  change jetMap (m + k) T x (Fin.castAdd k i) = jetMap m T (truncate m k x) i
  rw [jetMap_apply, jetMap_apply, Fin.sum_univ_add]
  have hzero : (∑ j : Fin k, if (Fin.natAdd m j).val ≤ (Fin.castAdd k i).val then
      T ((Fin.castAdd k i).val - (Fin.natAdd m j).val) (x (Fin.natAdd m j)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hi := i.isLt
    have h : ¬ (Fin.natAdd m j).val ≤ (Fin.castAdd k i).val := by
      change ¬ m + j.val ≤ i.val
      omega
    rw [ite_eq_right h]
  rw [hzero, add_zero]
  rfl

end Truncation

section Range

variable {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousAdd E]
  {F : Type v} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [ContinuousAdd F]

private theorem identity_coefficients_jetMap (m k : ℕ) :
    jetMap m (fun d => if d = k then ContinuousLinearMap.id ℂ E else 0) = shift (E := E) m k := by
  apply ContinuousLinearMap.ext
  intro x
  funext i
  rw [jetMap_monomial_apply]
  by_cases h : k ≤ i.val
  · rw [dite_eq_left h, shift_apply_of_le x i h]
    rfl
  · rw [dite_eq_right h, shift_apply_of_lt x i (Nat.lt_of_not_ge h)]

/-- Two operator coefficient sequences whose convolutions both multiply by the same
power of the parameter have closed forward range at every jet length at least that power. -/
def CoefficientJetClosedRangeStatement : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [T2Space E] [ContinuousAdd E]
    (F : Type v) [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [ContinuousAdd F]
    (T : ℕ → E →L[ℂ] F) (U : ℕ → F →L[ℂ] E) (k : ℕ),
    (∀ d x, (∑ a ∈ Finset.range (d + 1), U (d - a) (T a x)) = if d = k then x else 0) →
    (∀ d y, (∑ a ∈ Finset.range (d + 1), T (d - a) (U a y)) = if d = k then y else 0) →
    ∀ m, k ≤ m → IsClosed (Set.range (jetMap m T))

theorem coefficientJetClosedRange : CoefficientJetClosedRangeStatement.{u, v} := by
  intro E _ _ _ _ _ F _ _ _ _ T U k hUT hTU m hm
  let N := m + k
  let A := jetMap N T
  let B := jetMap N U
  have h₁ : B.comp A = shift (E := E) N k := by
    rw [← identity_coefficients_jetMap]
    apply coefficientJetComposition
    intro d x
    rw [hUT]
    split_ifs <;> rfl
  have h₂ : A.comp B = shift (E := F) N k := by
    rw [← identity_coefficients_jetMap]
    apply coefficientJetComposition
    intro d y
    rw [hTU]
    split_ifs <;> rfl
  have hClosed : IsClosed (Set.range A) := by
    apply higherJetClosedRange N k (by dsimp [N]; omega) A B
    · intro x
      exact congrArg (fun L : (Fin N → E) →L[ℂ] (Fin N → E) => L x) h₁
    · intro y
      exact congrArg (fun L : (Fin N → F) →L[ℂ] (Fin N → F) => L y) h₂
  let Q := truncate (E := E) m k
  let P := truncate (E := F) m k
  let s := extendZero (E := F) m k
  have hKer : P.toLinearMap.ker ≤ A.toLinearMap.range := by
    intro y hy
    have hy' : y ∈ Set.range (shift (E := F) N k) := by
      rw [range_shift]
      intro i hi
      have him : i.val < m := hi.trans_le hm
      have h := congrFun (LinearMap.mem_ker.mp hy : P y = 0) ⟨i.val, him⟩
      exact h
    obtain ⟨v, hv⟩ := hy'
    exact ⟨B v, (congrArg (fun L : (Fin N → F) →L[ℂ] (Fin N → F) => L v) h₂).trans hv⟩
  have hProj : IsClosed (Set.range (P.comp A)) := by
    apply (isClosed_range_comp_iff_of_rightInverse A P s (extendZero_rightInverse m k)).2
    rw [sup_eq_left.mpr hKer]
    exact hClosed
  have hRange : Set.range (P.comp A) = Set.range (jetMap m T) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Q x, (truncate_jetMap T m k x).symm⟩
    · rintro ⟨x, rfl⟩
      let x' := extendZero m k x
      refine ⟨x', (truncate_jetMap T m k x').trans ?_⟩
      exact congrArg (jetMap m T) (extendZero_rightInverse m k x)
  exact hRange ▸ hProj

/-- For an inverse with at most a simple pole, the coefficient-zero image itself is closed. -/
theorem isClosed_range_constant_of_simplePole [T2Space E]
    (T : ℕ → E →L[ℂ] F) (U : ℕ → F →L[ℂ] E) {k : ℕ} (hk : k ≤ 1)
    (hUT : ∀ d x, (∑ a ∈ Finset.range (d + 1), U (d - a) (T a x)) = if d = k then x else 0)
    (hTU : ∀ d y, (∑ a ∈ Finset.range (d + 1), T (d - a) (U a y)) = if d = k then y else 0) :
    IsClosed (Set.range (T 0)) := by
  have h := coefficientJetClosedRange E F T U k hUT hTU 1 hk
  let c (y : F) (_ : Fin 1) := y
  have he (x : Fin 1 → E) : jetMap 1 T x = c (T 0 (x 0)) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [jetMap_apply, c]
  have hr : Set.range (T 0) = c ⁻¹' Set.range (jetMap 1 T) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun _ => x, he _⟩
    · rintro ⟨x, hx⟩
      exact ⟨x 0, congrFun ((he x).symm.trans hx) 0⟩
  rw [hr]
  exact h.preimage (continuous_pi fun _ => continuous_id)

end Range

end Langlands.Archimedean.CoefficientJetClosedRange
