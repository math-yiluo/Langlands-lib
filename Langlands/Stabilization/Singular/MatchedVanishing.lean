import Langlands.Stabilization.Singular.RootPairMatch

/-! # Signed vanishing for ramified endoscopic groups at a common elliptic torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Geometric.Descent
open Endoscopy.LocalDuality Endoscopy.Weighted Endoscopy.Nonstandard
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- A single choice of pinning for the model suffices for all semisimple
points. It is enough to match the parameter on one elliptic maximal torus
of the centralizer to obtain vanishing for a ramified quasi-split group. -/
def MatchedVanishingStatement : Prop :=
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
          (∃ a : Choice F I.group, IsEllipticChoice F L a) ∧
          ∀ (a : Choice F I.group), IsEllipticChoice F L a →
          IsMaximalTorus (a.inclusion ≫ I.hom) ∧
          (∃ t, rationalPoints.map (a.inclusion ≫ I.hom) t = x) ∧
          ∀ (κ : fixedDual (fundamentalGroupGalois F I.group L hx))
            (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsQuasiSplit H),
            ¬ Conventions.groupUnramified H →
            (∃ j : a.torus.toGrp ⟶ H,
              IsEndoscopicEmbedding hG hH.isConnectedReductive (a.inclusion ≫ I.hom)
                (fixedCentreRestriction F L a.torus a.isMaximal.1 I.group hx a.inclusion κ) j) →
            HasModelCancellation M hG N x hx κ

end Langlands.Stabilization.Singular
