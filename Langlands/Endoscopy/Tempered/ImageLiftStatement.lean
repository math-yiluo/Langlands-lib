import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.GroupScheme.GaloisPointRational

/-! # A lifted presentation of ordinary group images -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open LieTrace TransferFactor
open scoped _root_.CategoryTheory.MonObj

/-- The image condition can use an isomorphism of maximal tori and a
conjugating element coming from the simply connected cover. -/
def ImageLiftStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), IsConnectedReductive S → IsConnectedReductive H →
    ∀ (h : rationalPoints H) (g : rationalPoints G),
      IsImage C.pinS C.pinH C.ell.toAddMonoidHom C.twist
          (rationalCoeffEquiv F H h) (rationalCoeffEquiv F G g) ↔
      ∃ (Y Z : CommGroupScheme (Spec (CommRingCat.of F))) (j : Y.toGrp ⟶ H) (k : Z.toGrp ⟶ S)
        (a : Y ≅ Z) (u : rationalPoints Y.toGrp)
        (r : affinePoints C.sc.cover (CommAlgCat.of F K)),
        IsMaximalTorus j ∧ IsMaximalTorus k ∧
        IsAdmissibleEmbedding C.pinS C.pinH C.ell.toAddMonoidHom k j a.hom ∧
        rationalPoints.map j u = h ∧
        coverPoints F K C.sc r * C.twist (GaloisPoint.extend F K G (rationalCoeffEquiv F G g)) *
            (coverPoints F K C.sc r)⁻¹ =
          GaloisPoint.extend F K S (rationalCoeffEquiv F S
            (rationalPoints.map k (rationalPoints.map (CommGroupScheme.groupHom a.hom) u)))

end Langlands.Endoscopy.Tempered
