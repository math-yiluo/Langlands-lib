import Langlands.Analysis.Meromorphic.CoordinateGluing
import Langlands.Analysis.Meromorphic.ScalarIdentity

/-! # Scalar meromorphy under surjective maps of parameters -/

noncomputable section

open Set
open scoped Manifold

set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

private theorem IsMeromorphicOn.pullback_surjective {m n : ℕ}
    {f : (Fin m → ℂ) → ℂ} {D : Set (Fin m → ℂ)}
    (hf : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) f D)
    (L : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (hL : Function.Surjective L) :
    IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) (f ∘ L) (L ⁻¹' D) := by
  have hcontinuous := L.toContinuousLinearMap.continuous
  have hopen := L.isOpenMap_of_finiteDimensional hL
  have hdiff := L.toContinuousLinearMap.differentiable
  refine ⟨hf.1.preimage hcontinuous, hf.2.1.preimage hopen,
    isHolomorphicOn_iff_differentiableOn_scalar.mpr
      ((isHolomorphicOn_iff_differentiableOn_scalar.mp hf.2.2.1).comp
        hdiff.differentiableOn (mapsTo_preimage L D)), ?_⟩
  intro x
  obtain ⟨W, hW, hconn, hxW, d, a, hd, hdnz, ha, hclear⟩ := hf.2.2.2 (L x)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hW.preimage hcontinuous) x hxW
  let B := Metric.ball x r
  have hxB : x ∈ B := Metric.mem_ball_self hr
  have himage : L '' B ⊆ W := image_subset_iff.mpr hsub
  have hmaps : MapsTo L B W := hsub
  refine ⟨B, Metric.isOpen_ball, (convex_ball x r).isConnected ⟨x, hxB⟩, hxB,
    d ∘ L, a ∘ L, (hd.differentiableOn.comp hdiff.differentiableOn hmaps).mdifferentiableOn,
    ?_, isHolomorphicOn_iff_differentiableOn_scalar.mpr
      ((isHolomorphicOn_iff_differentiableOn_scalar.mp ha).comp hdiff.differentiableOn hmaps),
    fun y hy => hclear (L y) ⟨hy.1, hmaps hy.2⟩⟩
  by_contra! hzero
  have hz : EqOn d 0 (L '' B) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hzero y hy
  obtain ⟨y, hy, hdy⟩ := hdnz
  exact hdy (differentiableOn_eqOn_zero_of_isPreconnected hd.differentiableOn hW hconn.2
    (hopen B Metric.isOpen_ball) himage ⟨L x, mem_image_of_mem _ hxB⟩ hz hy)

/-- Pulling a scalar meromorphic function back along a surjective complex linear map
preserves meromorphy, with the inverse image of the original holomorphy domain. -/
def SurjectiveMeromorphicParameterPullbackStatement : Prop :=
  ∀ (X Y : Type) [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ X] (L : X →ₗ[ℂ] Y), Function.Surjective L →
    ∀ (f : Y → ℂ) (D : Set Y), IsMeromorphicInCoordinatesOn f D →
      IsMeromorphicInCoordinatesOn (f ∘ L) (L ⁻¹' D)

theorem surjectiveMeromorphicParameterPullback : SurjectiveMeromorphicParameterPullbackStatement := by
  intro X Y _ _ _ _ _ L hL f D hf
  let : FiniteDimensional ℂ Y := hf.1
  let e : (Fin (Module.finrank ℂ Y) → ℂ) ≃ₗ[ℂ] Y := (Module.finBasis ℂ Y).equivFun.symm
  refine ⟨inferInstance, fun n c => ?_⟩
  let A := e.symm.toLinearMap.comp (L.comp c.toLinearMap)
  have hA : Function.Surjective A := e.symm.surjective.comp (hL.comp c.surjective)
  have h := (hf.2 _ e).pullback_surjective A hA
  have hcomp (z : Fin n → ℂ) : e (A z) = L (c z) := e.apply_symm_apply _
  simpa only [Function.comp_assoc, Function.comp_def, Set.preimage_preimage, hcomp] using h

end Langlands.Analysis.Meromorphic
