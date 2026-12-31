import Langlands.Endoscopy.Cover.ZPairGroup

/-! # The auxiliary torus and the correction to the third factor -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open TransferFactor TwistedTransferFactor LocalDuality TwistedTransferFactor.CentreLattice

/-- On the inverse image torus, multiply the parameter downstairs by the
restriction of the auxiliary central cocycle in cocharacter coordinates. -/
def auxiliaryCocycle {F K W : Type} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} (Z : ZExtension H)
    {U T : CommGroupScheme (Spec (CommRingCat.of F))}
    (k : U.toGrp ⟶ Z.H) (hU : IsTorus U.toGrp) (r : U ⟶ T)
    (a : W → Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ)
    (z : CentralPairing.Cochain K W Z.isZExtension.source_reductive) :=
  (fun w => (a w).comp (cocharacterMap F K r).toMultiplicative) *
    (pull (torusToFundamental F K U hU).toLinearMap ∘ CentralPairing.restrict
      hU.isConnectedReductive_of_fieldSplitting Z.isZExtension.source_reductive k z)

/-- A maximal torus of the endoscopic group has a maximal inverse image torus.
Every compatible rational point determines a unique point upstairs and the
corrected cocycle evaluates there as the product with the auxiliary character. -/
def AuxiliaryThirdStatement : Prop :=
  ∀ (F K W : Type) [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [Group W]
    (q : W →* (K ≃ₐ[F] K)) (art : Subgroup W → W → Kˣ) (pair : TorusPairingFamily F K W),
    TransferFactor.Toral.IsTorusCorrespondence F K q art pair →
    ∀ (H : GroupScheme (Spec (CommRingCat.of F))) (Z : ZExtension H)
      (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ H),
      IsMaximalTorus j →
      ∃ (U : CommGroupScheme (Spec (CommRingCat.of F))) (k : U.toGrp ⟶ Z.H)
        (hk : IsMaximalTorus k) (r : U ⟶ T),
        SubgroupFunctor.range k = (SubgroupFunctor.range j).comap Z.p ∧
        k ≫ Z.p = CommGroupScheme.groupHom r ≫ j ∧
        let point := fun y => GaloisPointComparison.rationalCoeffEquiv F U.toGrp y
        let proj := affinePointsTarget U.toGrp (CommGroupScheme.groupHom r) (CommAlgCat.of F F)
        (∀ (b : rationalPoints Z.H) (t : affinePoints T.toGrp (CommAlgCat.of F F)),
          zProjection Z b = affinePointsTarget T.toGrp j (CommAlgCat.of F F) t →
          ∃! y, rationalPoints.map k y = b ∧ proj (point y) = t) ∧
        ∀ a, IsDualCocycle q (cocharacterLattice.galoisRepresentation F K T) a →
          ∀ z ν, CentralPairing.ViaTorus q pair Z.isZExtension.source_reductive z ν →
            let c := auxiliaryCocycle Z k hk.1 r a z
            IsDualCocycle q (cocharacterLattice.galoisRepresentation F K U) c ∧
            ∀ y, pair U c (Abelianization.of (point y)) =
              pair T a (Abelianization.of (proj (point y))) * ν (rationalPoints.map k y)

end Langlands.Endoscopy.Cover
