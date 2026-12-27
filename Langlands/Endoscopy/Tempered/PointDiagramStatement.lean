import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.Endoscopy.TransferFactor.RelativeStatements
import Langlands.Endoscopy.Weighted.LocalExponential

/-! # Ordinary endoscopic diagrams on rational group points -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace TransferFactor
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- A group diagram with a rational identification of the tori and a lift
of the inner conjugation to the simply connected cover. -/
structure PointDiagram {F K : Type} [Field F] [Field K] [Algebra F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (h : rationalPoints H) (g : rationalPoints G) where
  X : CommGroupScheme (Spec (CommRingCat.of F))
  Y : CommGroupScheme (Spec (CommRingCat.of F))
  Z : CommGroupScheme (Spec (CommRingCat.of F))
  i : X.toGrp ⟶ G
  j : Y.toGrp ⟶ H
  k : Z.toGrp ⟶ S
  hi : IsMaximalTorus i
  hj : IsMaximalTorus j
  hk : IsMaximalTorus k
  a : Y ≅ Z
  b : X ≅ Z
  admissible : IsAdmissibleEmbedding C.pinS C.pinH C.ell.toAddMonoidHom k j a.hom
  lift : affinePoints C.sc.cover (CommAlgCat.of F K)
  inner : ∀ t : affinePoints X.toGrp (CommAlgCat.of F K),
    affinePointsTarget _ k (CommAlgCat.of F K)
        (affinePointsTarget _ (CommGroupScheme.groupHom b.hom) (CommAlgCat.of F K) t) =
      coverPoints F K C.sc lift * C.twist (affinePointsTarget _ i (CommAlgCat.of F K) t) *
        (coverPoints F K C.sc lift)⁻¹
  t : rationalPoints X.toGrp
  u : rationalPoints Y.toGrp
  source : rationalPoints.map i t = g
  target : rationalPoints.map j u = h
  point : rationalPoints.map (CommGroupScheme.groupHom b.hom) t =
    rationalPoints.map (CommGroupScheme.groupHom a.hom) u

/-- Lie diagrams correspond under exponentiation to lifted group diagrams
with strongly regular outer entries. -/
def PointDiagramStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), IsConnectedReductive G → IsConnectedReductive S →
      IsConnectedReductive H → ∀ (y : Space H) (x : Space G) (h : rationalPoints H)
      (g : rationalPoints G), IsLieExponential H y h → IsLieExponential G x g →
      (Nonempty (C.Diagram y x) ↔
        IsStronglyRegularPoint F K (rationalCoeffEquiv F G g) ∧
        IsStronglyRegularPoint F K (rationalCoeffEquiv F H h) ∧ Nonempty (PointDiagram C h g))

end Langlands.Endoscopy.Tempered
