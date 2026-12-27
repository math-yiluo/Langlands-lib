import Langlands.Endoscopy.Tempered.PointDiagramStatement

/-! # Ordinary image relations on the group and Lie algebra -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace TransferFactor
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- A strongly regular source allows descent to a rational identification
of tori. On exponential pairs this identifies Lie diagrams with the group
image relation and strong regularity at both ends. -/
def ImageDescentStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), IsConnectedReductive G → IsConnectedReductive S →
    IsConnectedReductive H → ∀ (h : rationalPoints H) (g : rationalPoints G),
    (IsStronglyRegularPoint F K (rationalCoeffEquiv F G g) →
      (Nonempty (PointDiagram C h g) ↔ IsImage C.pinS C.pinH C.ell.toAddMonoidHom C.twist
        (rationalCoeffEquiv F H h) (rationalCoeffEquiv F G g))) ∧
    (∀ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (y : Space H) (x : Space G), IsLieExponential H y h → IsLieExponential G x g →
      (Nonempty (C.Diagram y x) ↔
        IsStronglyRegularPoint F K (rationalCoeffEquiv F G g) ∧
        IsStronglyRegularPoint F K (rationalCoeffEquiv F H h) ∧
        IsImage C.pinS C.pinH C.ell.toAddMonoidHom C.twist
          (rationalCoeffEquiv F H h) (rationalCoeffEquiv F G g)))

end Langlands.Endoscopy.Tempered
