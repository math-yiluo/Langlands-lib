import Langlands.Global.GeneralLinearResidualIntervalJoin
import Langlands.Analysis.SeveralComplex.HolomorphicHyperplaneDivision

/-! # The complex centre plane and its difference hyperplanes -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {ι : Type*} [Fintype ι]

/-- The centre condition on finitely many interval translations. In interval
coordinates `w i` is the length of the interval times its block rank. -/
def complexCentreForm (w : ι → ℂ) : (ι → ℂ) →L[ℂ] ℂ :=
  ∑ i, w i • ContinuousLinearMap.proj i

theorem complexCentreForm_apply (w s : ι → ℂ) : complexCentreForm w s = ∑ i, w i * s i := by
  simp [complexCentreForm, smul_eq_mul]

/-- Remove the common weighted mean, preserving all parameter differences. -/
def complexCentreProject (w : ι → ℂ) (hw : ∑ i, w i ≠ 0) (s : ι → ℂ) :
    (complexCentreForm w).ker :=
  ⟨fun i => s i - complexCentreForm w s / ∑ j, w j, by
    change complexCentreForm w (fun i => s i - complexCentreForm w s / ∑ j, w j) = 0
    rw [complexCentreForm_apply]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← complexCentreForm_apply]
    rw [mul_div_assoc', mul_comm (∑ i, w i), mul_div_cancel_right₀ _ hw, sub_self]⟩

/-- A centre difference, as a form on the rank-weighted centre plane. -/
def complexCentreDifference (w : ι → ℂ) (p : ι × ι) :
    (complexCentreForm w).ker →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p.1 -
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p.2).comp
      (complexCentreForm w).ker.subtypeL

theorem complexCentreDifference_project (w : ι → ℂ) (hw : ∑ i, w i ≠ 0)
    (s : ι → ℂ) (p : ι × ι) :
    complexCentreDifference w p (complexCentreProject w hw s) = s p.1 - s p.2 := by
  change (s p.1 - _) - (s p.2 - _) = s p.1 - s p.2
  ring

section Ordered

variable [LinearOrder ι] (w : ι → ℂ) (hw : ∑ i, w i ≠ 0)
include hw

theorem complexCentreDifference_ne_zero {p : ι × ι} (hp : p.1 < p.2) :
    complexCentreDifference w p ≠ 0 := by
  intro h
  have he := complexCentreDifference_project w hw (Pi.single p.1 (1 : ℂ)) p
  simp [h, hp.ne'] at he

/-- Distinct increasing pairs have transverse difference hyperplanes on the
centre plane. A vector at a coordinate belonging to the first pair and
outside the second supplies the direction after removing its weighted mean. -/
theorem exists_complexCentreDifference_tangent {p q : ι × ι} (hp : p.1 < p.2) (hq : q.1 < q.2)
    (hpq : p ≠ q) :
    ∃ x : (complexCentreForm w).ker, complexCentreDifference w p x = 1 ∧
      complexCentreDifference w q x = 0 := by
  by_cases h : p.1 ≠ q.1 ∧ p.1 ≠ q.2
  · refine ⟨complexCentreProject w hw (Pi.single p.1 1), ?_, ?_⟩
    · rw [complexCentreDifference_project]
      simp [hp.ne']
    · rw [complexCentreDifference_project]
      simp [h.1.symm, h.2.symm]
  · have h' : p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
      have he : p.1 = q.1 ∨ p.1 = q.2 := by
        by_contra hh
        exact h ⟨fun hl => hh (.inl hl), fun hr => hh (.inr hr)⟩
      rcases he with he | he
      · exact ⟨fun h₁ => hp.ne' (h₁.trans he.symm), fun h₂ => hpq (Prod.ext he h₂)⟩
      · refine ⟨fun h₁ => lt_asymm hp ?_, fun h₂ => hp.ne' (h₂.trans he.symm)⟩
        rwa [he, h₁]
    refine ⟨complexCentreProject w hw (Pi.single p.2 (-1)), ?_, ?_⟩
    · rw [complexCentreDifference_project]
      simp [hp.ne]
    · rw [complexCentreDifference_project]
      simp [h'.1.symm, h'.2.symm]

/-- Holomorphic division by the product of the selected centre difference
equations is valid on the central-character plane. -/
theorem exists_holomorphic_quotient_by_centre_differences
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (S : Finset (ι × ι)) (hS : ∀ p ∈ S, p.1 < p.2) (c : ι × ι → ℂ)
    {U : Set (complexCentreForm w).ker} (hU : IsOpen U)
    {A : (complexCentreForm w).ker → E} (hA : DifferentiableOn ℂ A U)
    (hzero : ∀ p ∈ S, ∀ x ∈ U, complexCentreDifference w p x = c p → A x = 0) :
    ∃ B : (complexCentreForm w).ker → E, DifferentiableOn ℂ B U ∧
      ∀ x ∈ U, (∏ p ∈ S, (complexCentreDifference w p x - c p)) • B x = A x :=
  Langlands.Analysis.SeveralComplex.exists_differentiableOn_smul_eq_of_vanishes_on_hyperplanes
    S (complexCentreDifference w) c hU hA
    (fun p hp => complexCentreDifference_ne_zero w hw (hS p hp))
    (fun p hp q hq hpq => exists_complexCentreDifference_tangent w hw (hS p hp) (hS q hq) hpq)
    hzero

end Ordered

end Langlands.Global.GeneralLinearResidual
