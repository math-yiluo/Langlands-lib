import Langlands.Endoscopy.Cover.ZPairCorrection
import Langlands.Endoscopy.TransferFactor.ToralRelativeStatements

/-! # The ordinary comparison character on the auxiliary group -/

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

universe u

/-- Compare a classical splitting with the one in the target of a z-pair.
The resulting ordinary character on the entire auxiliary group restricts to
the inverse prime character. Its parameter is the ratio of the two corrections
for every presentation of the classical splitting by a twisted section. -/
def ZPairCharacterStatement : Prop :=
  ∀ (F K W : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W] (q : W →ₜ* (K ≃ₐ[F] K))
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    (H : GroupScheme (Spec (CommRingCat.of F))) (Z : ZExtension H)
    (J : MatrixLGroup W) (d : DualRealization D K Z J),
    IsClosed (J.dual : Set (ComplexGL J.n)) → RespectsGalois d q.toMonoidHom →
    ∀ (ξ : ZPair.Hom d) (s : W →ₜ* D.group), (∀ w, source D (s w) = w) →
    (∀ w (h k : (source D).ker), s w * h.val = k.val * s w →
      d.s w * d.i h = d.i k * d.s w) →
    let coord := AnalyticDual.character (newAction K Z)
    let factor := fun z : ordinaryCocycles (newAction K Z) q =>
      ∀ w, ξ.ξ (s w) = d.new ((coord (z.val w))⁻¹) * d.s w
    (∃! z, factor z) ∧
    ∀ z, factor z →
      (∀ (e : W → D.group) (t : TwoCocycle (oldCentreAction K Z))
        (u₀ : ParameterCochain t q) (u₁ : ParameterCochain (adjointCocycle (zCentreMap K Z) t) q),
        (∀ w, s w = (d.old (AnalyticDual.character (oldCentreAction K Z) (u₀.val w))).val * e w) →
        (∀ w, ξ.ξ (e w) = d.new ((coord (u₁.val w))⁻¹) * d.s w) →
        ∀ w, z.val w = u₁.val w / analyticPull (zCentreMap K Z) (u₀.val w)) ∧
      ∀ (art : Subgroup W → W → Kˣ) (P : TorusPairingFamily F K W),
        TransferFactor.Toral.IsTorusCorrespondence F K q.toMonoidHom art P →
        let h := Z.isZExtension.source_reductive
        let b := fun w => coord (z.val w)
        let paired := CentralPairing.ViaTorus q.toMonoidHom P h b
        (∃! ν, paired ν) ∧
        ∀ ν, paired ν →
          ν.comp (rationalPoints.map Z.i) = (ξ.lambdaH P .prime)⁻¹ ∧
          ν.comp (rationalPoints.map Z.i) = ξ.lambdaH P .renormalized ∧
          ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
            (f : T.toGrp ⟶ Z.H),
            ν.comp (rationalPoints.map f) = CentralPairing.torus P hT
              (CentralPairing.restrict hT.isConnectedReductive_of_fieldSplitting h f b)

end Langlands.Endoscopy.Cover
