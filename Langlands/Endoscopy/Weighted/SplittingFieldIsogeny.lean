import Langlands.Endoscopy.Weighted.SplittingFieldChart
import Langlands.Endoscopy.Weighted.ToralChartMultiple
import Langlands.Endoscopy.Weighted.ToralCentralizersProof

/-! # Differentials of torus maps between centralizers of matched vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.SplittingFieldLift

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G₁ G₂ : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G₁.X.hom] [IsAffineHom G₂.X.hom]
  (φ : SeparableClosure F ≃ₐ[F] K) (P₁ : GaloisPinningData F K G₁) (P₂ : GaloisPinningData F K G₂)
  [IsAffineHom P₁.torus.toGrp.X.hom] [IsAffineHom P₂.torus.toGrp.X.hom]

local notation "Ω" => SeparableClosure F
local notation "CB" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- The scalar extension through `φ.symm`, as an integral linear map. -/
abbrev sepInt : K →ₗ[ℤ] Ω := φ.symm.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap

/-- **Differentials of matched torus maps.** Let `V` and `W` be rational
vectors put on the pinned tori over `K` at `U` and at its toral transport, by
conjugators that identify tori `T₁`, `T₂` with the pinned tori over the
separable closure. If `f : T₁ → T₂` represents `n` times the rational
comparison of characters in the pulled-back charts, then its differential
carries the vector of `T₁` over `V` to `n • W`. -/
theorem target_target_multiple [LocallyOfFiniteType G₂.X.hom]
    {ψ : Isogeny (LocalDuality.pinningDatum P₁) (LocalDuality.pinningDatum P₂)}
    (hK : ToralUnits ψ K) (hΩ : ToralUnits ψ Ω)
    {T₁ T₂ : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T₁.toGrp.X.hom] [IsAffineHom T₂.toGrp.X.hom]
    {j₁ : T₁.toGrp ⟶ G₁} {j₂ : T₂.toGrp ⟶ G₂} (hj₁ : Mono j₁.hom.hom)
    {g₁ : Lie.AffinePoints G₁ K} {g₂ : Lie.AffinePoints G₂ K}
    {c₁ : (CB).obj T₁ ≅ (CB).obj P₁.torus} {c₂ : (CB).obj T₂ ≅ (CB).obj P₂.torus}
    (hc₁ : ConjugatesTori Ω j₁ P₁.inclusion (sepPoint φ g₁) c₁)
    (hc₂ : ConjugatesTori Ω j₂ P₂.inclusion (sepPoint φ g₂) c₂)
    {n : ℕ} {f : T₁ ⟶ T₂}
    (hf : RepresentsMultiple ((sepDatum φ P₁).weightEquiv.trans (chartPullback c₁))
      ((sepDatum φ P₂).weightEquiv.trans (chartPullback c₂)) ψ.pull n f)
    {V : Additive (lieKernel G₁ F)} {W : Additive (lieKernel G₂ F)}
    {U : ToralPoint (LocalDuality.pinningDatum P₁) K}
    (hV : adjoint G₁ K g₁ (lieKernelMapLinear G₁ (Algebra.ofId F K) V) =
      DiagramLieCoverTorus.vec P₁ U)
    (hW : adjoint G₂ K g₂ (lieKernelMapLinear G₂ (Algebra.ofId F K) W) =
      DiagramLieCoverTorus.vec P₂ (toralTransport ψ K hK U))
    (v : Additive (lieKernel T₁.toGrp F)) (hv : Lie.targetMapLinear j₁ F v = V) :
    Lie.targetMapLinear j₂ F (Lie.targetMapLinear (CommGroupScheme.groupHom f) F v) = n • W := by
  let e₁ := (sepDatum φ P₁).weightEquiv.trans (chartPullback c₁)
  let e₂ := (sepDatum φ P₂).weightEquiv.trans (chartPullback c₂)
  let hs₁ := isSplitTorus_of_iso φ P₁ c₁
  let hs₂ := isSplitTorus_of_iso φ P₂ c₂
  let X := sepValues φ P₁ U
  -- the vector of `T₁` over the separable closure
  have hv' : lieKernelMap T₁.toGrp (Algebra.ofId F Ω) v.toMul =
      (toralCoordinate.lift hs₁ e₁ X).toMul := by
    apply lieKernelTarget_injective j₁ Ω hj₁
    have h1 := congrArg Additive.toMul (extend_eq_chartVector φ P₁ hV hc₁)
    rw [← hv] at h1
    exact (lieKernelMap_target j₁ (Algebra.ofId F Ω) v.toMul).symm.trans h1
  -- the second vector over the separable closure
  have hW' : lieKernelMapLinear G₂ (Algebra.ofId F Ω) W =
      toralCoordinate.chartVector j₂ hs₂ e₂ (toralTransport ψ Ω hΩ X) := by
    rw [extend_eq_chartVector φ P₂ hW hc₂]
    congr 1
    exact (toralTransport_postcomp hK hΩ (sepInt φ) U).symm
  apply Lie.lieKernelMapLinear_base_injective F Ω G₂
  rw [map_nsmul, hW', ← map_nsmul]
  apply Additive.toMul.injective
  change lieKernelMap G₂ (Algebra.ofId F Ω) (Lie.targetMap j₂ F
      (Lie.targetMap (CommGroupScheme.groupHom f) F v.toMul)) =
    Lie.targetMap j₂ Ω (toralCoordinate.lift hs₂ e₂ (n • toralTransport ψ Ω hΩ X)).toMul
  rw [lieKernelMap_target, lieKernelMap_target, hv',
    target_lift_multiple hs₁ hs₂ e₁ e₂ hf hΩ X]

end Langlands.Endoscopy.Weighted.SplittingFieldLift
