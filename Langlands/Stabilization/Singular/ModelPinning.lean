import Langlands.Endoscopy.Weighted.LiePinnedModel
import Langlands.Endoscopy.Weighted.DiagramStandardLevi

/-! # A rational chamber and model torus at hyperspecial level -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Stabilization.Singular
open GroupScheme Endoscopy.Weighted
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Construct the pinning from a simultaneous maximal split torus, with
the integral centralizer itself as the relative pinning torus. -/
def ModelPinningStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (N : IntegralModel ↥𝒪[F] F G), IsReductive N.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : Smooth G.X.hom := hG.smooth
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (j : S.toGrp ⟶ N.group),
      IsSplitTorus S.toGrp ∧ IsClosedSubgroup j ∧
      IsMaximalSplitTorus
        (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj S)
        ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j) ∧
      IsMaximalSplitTorus (N.genericTorusMap S j) ∧
      ∃ p : GaloisPinningData F (AlgebraicClosure F) G,
        let M : DiagramPinned F (AlgebraicClosure F) := { group := G, pin := p }
        M.RationalChamber ∧ (∃ r, r ≫ p.inclusion = N.genericTorusMap S j) ∧
        (torusCentralizer (N.genericTorusMap S j)).IsRepresentedBy p.inclusion ∧
        ∃ B : LiePinnedModel M N, (torusCentralizer j).IsRepresentedBy B.inclusion

end Langlands.Stabilization.Singular
