import Langlands.Endoscopy.Cover.TorusFunctor
import Langlands.Endoscopy.TwistedTransferFactor.Lambda

/-! # The cochain and central character of a z-pair in the cover comparison -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Data Parameter Generic TransferFactor TwistedTransferFactor LocalDuality
open TwistedTransferFactor.CentreLattice TwistedTransferFactor.ZPair

universe u v

section
variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} (Z : ZExtension H)

/-- Galois action on the character lattice of the original dual centre. -/
abbrev oldCentreAction := fundamentalGroupGalois F H K Z.isZExtension.target_reductive

/-- The lattice projection dual to inclusion of the original centre. -/
def zCentreMap [IsSepClosure F K] : Representation.IntertwiningMap (newAction K Z)
    (oldCentreAction K Z) where
  toLinearMap := projection K Z
  isIntertwining' σ := LinearMap.ext fun a =>
    (algebraicFundamentalGroupMap F K Z.H H Z.isZExtension.source_reductive
      Z.isZExtension.target_reductive (chosenChoice F Z.H Z.isZExtension.source_reductive)
      (chosenChoice F H Z.isZExtension.target_reductive) Z.p).2.2.1 σ a

end

/-- Compute the cochain of a z-pair from the image of the pinning-preserving
section. Its inverse gives the parameter on the auxiliary cover. Projecting
this inverse to the central torus gives the inverse KS character. -/
def ZPairCorrectionStatement : Prop :=
  ZProjectionStatement.{u,u} → ZParameterStatement.{u,u} →
  ∀ (F K W : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W] (q : W →ₜ* (K ≃ₐ[F] K))
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    (H : GroupScheme (Spec (CommRingCat.of F))) (Z : ZExtension H)
    (J : MatrixLGroup W) (d : DualRealization D K Z J),
    IsClosed (J.dual : Set (ComplexGL J.n)) → RespectsGalois d q.toMonoidHom →
    ∀ (ξ : ZPair.Hom d) (e : W → D.group) (t : TwoCocycle (oldCentreAction K Z)),
    Continuous e → (∀ w, source D (e w) = w) →
    (∀ w (h k : (source D).ker), e w * h.val = k.val * e w →
      d.s w * d.i h = d.i k * d.s w) →
    (∀ w v, e w * e v = (d.old (TwoCocycle.eval _ t (q w, q v))).val * e (w * v)) →
    let coord := AnalyticDual.character (newAction K Z)
    let factor := fun u₁ : ParameterCochain (adjointCocycle (zCentreMap K Z) t) q =>
      ∀ w, ξ.ξ (e w) = d.new ((coord (u₁.val w))⁻¹) * d.s w
    (∃! u₁, factor u₁) ∧
    ∀ u₁, factor u₁ →
      (∀ w, pull (inclusion K Z) (coord (u₁.val w)) = (ξ.parameter w)⁻¹) ∧
      ∀ {M N : Type u} [AddCommGroup M] [AddCommGroup N]
        (ρ : Representation ℤ (K ≃ₐ[F] K) M) (τ : Representation ℤ (K ≃ₐ[F] K) N)
        (f : Representation.IntertwiningMap τ ρ)
        (l : Representation.IntertwiningMap τ (newAction K Z))
        (i : Representation.IntertwiningMap (centralAction K Z) τ),
        (∀ a, l (i a) = inclusion K Z a) → (∀ a, f (i a) = 0) →
        ∀ {S₁ : Type v} [CommGroup S₁] [TopologicalSpace S₁]
          (A : ordinaryCocycles τ q →* (S₁ →ₜ* ℂˣ)) (P : TorusPairingFamily F K W)
          (embZ : rationalPoints Z.Z.toGrp →* S₁),
          (∀ (c : ordinaryCocycles τ q) b, A c (embZ b) =
            CentralPairing.torus P Z.isZExtension.induced.isTorus
              (fun w => AnalyticDual.character (centralAction K Z) (analyticPull i (c.val w))) b) →
          ∀ (k r : W → AnalyticDual ρ) (z : ordinaryCocycles τ q),
          (∀ w, z.val w = analyticPull f (k w) * analyticPull l (u₁.val w) /
            analyticPull f (r w)) →
          ∀ b, A z (embZ b) = (ξ.lambdaH P .prime b)⁻¹ ∧
            A z (embZ b) = ξ.lambdaH P .renormalized b

end Langlands.Endoscopy.Cover
