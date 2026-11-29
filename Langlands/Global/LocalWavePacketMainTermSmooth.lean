import Langlands.Global.AdelicSymmetricFamilyDensity

/-! # Smoothness of the coefficients of a localized wave packet

In Lapid 2011, §8, the imaginary parameter ranges over a compact support in a domain of
holomorphy. The cutoff times the restricted coefficient is smooth on the whole real slice. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Global.MainTermEuclidean

open Langlands.GroupScheme AdelicGroupPoints Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] {P : GroupScheme (Spec (CommRingCat.of F))}

/-- Multiplying the restriction of a holomorphic coefficient by a smooth cutoff gives a smooth
function on the imaginary slice if the cutoff is supported inside the domain of holomorphy. -/
theorem contDiff_mul_comp_imaginaryParameter {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    {c : (Fin n → ℝ) → ℂ} {f : ComplexCharacterParameter F P → ℂ}
    {S : Set (Fin n → ℝ)} {D : Set (ComplexCharacterParameter F P)}
    (hS : IsClosed S) (hc : ContDiff ℝ ∞ c) (hc0 : ∀ x ∉ S, c x = 0)
    (hf : IsMeromorphicInCoordinatesOn f D)
    (hD : (fun x => imaginaryParameter F P (e x)) '' S ⊆ D) :
    ContDiff ℝ ∞ (fun x => c x * f (imaginaryParameter F P (e x))) := by
  obtain ⟨hfin, hmero⟩ := hf
  let m := Module.finrank ℂ (ComplexCharacterParameter F P)
  let eC : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P :=
    (Module.finBasis ℂ (ComplexCharacterParameter F P)).equivFun.symm
  obtain ⟨hopen, -, hholo, -⟩ := hmero m eC
  have hdiff : DifferentiableOn ℂ (f ∘ eC) (eC ⁻¹' D) := fun z hz =>
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp (hholo (ContinuousLinearMap.id ℂ ℂ) z hz)
  let A : (Fin n → ℝ) →L[ℝ] (Fin m → ℂ) :=
    LinearMap.toContinuousLinearMap
      ((eC.symm.toLinearMap.restrictScalars ℝ) ∘ₗ (imaginaryParameter F P) ∘ₗ e.toLinearMap)
  have hA (x : Fin n → ℝ) : eC (A x) = imaginaryParameter F P (e x) := by
    simp [A]
  have hdiffA : ContDiffOn ℝ ∞ ((f ∘ eC) ∘ A) (A ⁻¹' (eC ⁻¹' D)) :=
    ((Langlands.Analysis.contDiffOn_of_differentiableOn hopen hdiff).restrict_scalars ℝ).comp
      A.contDiff.contDiffOn (fun _ hx => hx)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ S
  · have hxA : x ∈ A ⁻¹' (eC ⁻¹' D) := by
      change eC (A x) ∈ D
      rw [hA]
      exact hD ⟨x, hx, rfl⟩
    have h := hdiffA.contDiffAt ((hopen.preimage A.continuous).mem_nhds hxA)
    simpa only [Function.comp_apply, hA] using hc.contDiffAt.mul h
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
    exact mul_eq_zero.mpr (Or.inl (hc0 y hy))

end Langlands.Global.MainTermEuclidean
