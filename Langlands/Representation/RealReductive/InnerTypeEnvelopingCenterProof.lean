import Langlands.Algebra.AdjointExponential
import Langlands.Representation.RealReductive.InnerTypeLieCenterProof

/-! # Inner type fixes the center of the universal enveloping algebra -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem envelopingAut_fixes_center_of_inner
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (e : L ≃ₗ⁅ℂ⁆ L) (he : LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv ∈
      innerAutomorphismGroup L) {z : UniversalEnvelopingAlgebra ℂ L}
    (hz : z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
    envelopingAut e z = z := by
  classical
  let toUnits : (L ≃ₗ⁅ℂ⁆ L) →* (Module.End ℂ L)ˣ :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ L).symm.toMonoidHom.comp
      lieEquivToLinearEquivHom
  let H : Subgroup (L ≃ₗ⁅ℂ⁆ L) := (MulAction.stabilizer _ z).comap envelopingAutHom
  have hclosure : innerAutomorphismGroup L ≤ H.map toUnits := by
    apply (Subgroup.closure_le _).mpr
    rintro a ⟨x, ha⟩
    let b := Module.finBasis ℂ L
    obtain ⟨B, hmatrix, hfix⟩ := Langlands.Algebra.exists_exp_ad_lift b x
    have hB : B.toLinearMap = (a : Module.End ℂ L) := by
      apply (LinearMap.toMatrix b b).injective
      rw [hmatrix, ha, toMatrix_expAd]
    have hbij : Function.Bijective B := by
      change Function.Bijective (B.toLinearMap : L → L)
      rw [hB]
      exact (LinearMap.GeneralLinearGroup.toLinearEquiv a).bijective
    let f := LieEquiv.ofBijective B hbij
    refine ⟨f, ?_, ?_⟩
    · change envelopingMap B z = z
      exact hfix z fun y => ((Subalgebra.mem_center_iff.mp hz) y).symm
    · apply Units.ext
      exact hB
  obtain ⟨f, hf, hfe⟩ := hclosure he
  have h : f = e := by
    ext x
    exact congrArg (fun a : (Module.End ℂ L)ˣ => (a : Module.End ℂ L) x) hfe
  simpa only [h] using (show envelopingAut f z = z from hf)

/-- The extension of the complex adjoint action of an inner-type group fixes the center
of its universal enveloping algebra. -/
theorem innerTypeEnvelopingCenter : InnerTypeEnvelopingCenterStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR g z hz
  exact envelopingAut_fixes_center_of_inner (R.complexAdjoint g) (hR g) hz

end Langlands.RealReductive
