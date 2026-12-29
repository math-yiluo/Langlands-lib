import Langlands.Stabilization.Singular.RelativeParameter
import Langlands.Stabilization.Singular.CommonTorusVanishing

/-! # Spherical vanishing for relatively regular matches -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Geometric.Descent
open Endoscopy.LocalDuality Endoscopy.Weighted Endoscopy.Nonstandard
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Construct the parameter from a fixed dual central element of the
matching group, compare its toral pairing, and give signed cancellation
for a ramified matching group. -/
def RelativeVanishingStatement : Prop :=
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
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
        (hi : IsMaximalTorus i) (t : rationalPoints T.toGrp),
        let x := rationalPoints.map i t
        let I := fullCentralizer hG x
        SemisimplePoint.IsSemisimple x ∧
        ∃ (hx : IsConnectedReductive I.group) (a : T.toGrp ⟶ I.group),
          a ≫ I.hom = i ∧ IsMaximalTorus a ∧
          ∀ (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsQuasiSplit H)
            (j : T.toGrp ⟶ H) (z : fixedDual (fundamentalGroupGalois F H L hH.isConnectedReductive)),
            let s := fixedCentreRestriction F L T hi.1 H hH.isConnectedReductive j z
            IsEndoscopicEmbedding hG hH.isConnectedReductive i s j →
            IsGeometricallyRelativelyRegular hG hH.isConnectedReductive i j t →
            SemisimplePoint.IsSemisimple (rationalPoints.map j t) ∧
            ∃ κ : fixedDual (fundamentalGroupGalois F I.group L hx),
              fixedCentreRestriction F L T hi.1 I.group hx a κ = s ∧
              (∀ κ', fixedCentreRestriction F L T hi.1 I.group hx a κ' = s → κ' = κ) ∧
              (∀ u : TorusH1 F L T, singularPairing F L I.group hx κ (schemeH1Map F L a u) =
                descendedTate F L T hi.1 s u) ∧
              (¬ Conventions.groupUnramified H → HasModelCancellation M hG N x hx κ)

end Langlands.Stabilization.Singular
