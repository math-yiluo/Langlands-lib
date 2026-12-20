import Langlands.Endoscopy.Weighted.DiagramLeviCover
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Rational.CenterSplitComponent
import Mathlib.NumberTheory.LocalField.Basic

/-! # Rational index for a Levi in the ambient simply connected cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

/-- The rational image of the covering Levi has finite index after adjoining
the scheme centre. Adjoining this centre preserves adjoint orbits. -/
def LeviCoverIndexStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    [Field K] [Algebra F K] [IsAlgClosure F K]
    {p n : DiagramPinned F K} (f : p.group ⟶ n.group),
    IsAmbientLeviCover (p := p) (n := n) f →
    ((rationalPoints.map f).range ⊔ schemeCenterPoints n.group).FiniteIndex ∧
      ∀ r ∈ schemeCenterPoints n.group, ∀ X : n.lie,
        adjoint n.group F (rationalCoeffEquiv F n.group r) X = X

end Langlands.Endoscopy.Weighted
