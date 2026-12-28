import Langlands.Endoscopy.Tempered.PointDiagramStatement

/-! # Recognizing endoscopic rows via the quasi-split group -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace TransferFactor
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- Strongly regular endoscopic points with a strongly regular image in the
quasi-split group. No rational image in the inner form is required. -/
def ChartRows.QuasiSplitRow {F K : Type} [Field F] [Field K] [Algebra F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (h : rationalPoints H) : Prop :=
  IsStronglyRegularPoint F K (rationalCoeffEquiv F H h) ∧
  ∃ s : rationalPoints S, IsStronglyRegularPoint F K (rationalCoeffEquiv F S s) ∧
    IsImage (G' := S) C.pinS C.pinH C.ell.toAddMonoidHom (MulEquiv.refl _)
      (rationalCoeffEquiv F H h) (rationalCoeffEquiv F S s)

open ChartRows

/-- An exponential on the endoscopic side has a quasi-split group row
exactly when its logarithm admits an ordinary quasi-split Lie image. In
particular the logarithm belongs to the pinned row locus. -/
def QuasiSplitRowsStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), IsConnectedReductive S → IsConnectedReductive H →
    ∀ (y : Space H) (h : rationalPoints H), IsLieExponential H y h →
      (QuasiSplitRow C h ↔ ∃ z, Nonempty (C.ImageAt y z)) ∧
      (QuasiSplitRow C h → y ∈ C.Rows)

end Langlands.Endoscopy.Tempered
