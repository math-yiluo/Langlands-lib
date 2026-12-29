import Langlands.Stabilization.Singular.RootPairMatch

/-! # Ramified spherical vanishing at an arbitrary common maximal torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Geometric.Descent
open Endoscopy.LocalDuality Endoscopy.Weighted Endoscopy.Nonstandard
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The common torus containing the semisimple point can be any maximal
rational torus. Its lift to the full centralizer is unique. -/
def CommonTorusVanishingStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    HasSimplyConnectedDerivedGroup G →
    ∀ N : IntegralModel ↥𝒪[F] F G, IsReductive N.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : Smooth G.X.hom := hG.smooth
    let L := AlgebraicClosure F
    ∃ p : GaloisPinningData F L G,
      let M : DiagramPinned F L := { group := G, pin := p }
      M.RationalChamber ∧ Nonempty (LiePinnedModel M N) ∧
      ∀ x : rationalPoints G, SemisimplePoint.IsSemisimple x →
        let I := fullCentralizer hG x
        ∃ hx : IsConnectedReductive I.group,
          ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G),
            ∀ hi : IsMaximalTorus i, (∃ t, rationalPoints.map i t = x) →
            ∃ a : T.toGrp ⟶ I.group, a ≫ I.hom = i ∧
              (∀ b, b ≫ I.hom = i → b = a) ∧ IsMaximalTorus a ∧
              ∀ (κ : fixedDual (fundamentalGroupGalois F I.group L hx))
                (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsQuasiSplit H),
                ¬ Conventions.groupUnramified H →
                (∃ j : T.toGrp ⟶ H, IsEndoscopicEmbedding hG hH.isConnectedReductive i
                  (fixedCentreRestriction F L T hi.1 I.group hx a κ) j) →
                HasModelCancellation M hG N x hx κ

end Langlands.Stabilization.Singular
