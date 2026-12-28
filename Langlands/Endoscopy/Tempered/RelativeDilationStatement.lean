import Langlands.Endoscopy.Tempered.OrdinaryDilationStatement
import Langlands.Endoscopy.LieKernel.RelativeValueUnique

/-! # Square dilation of the ordinary relative Lie algebra transfer factor -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted.RationalLie
open LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie LieKernel.Instances

/-- Relative values with the two pairs fixed and all diagrams allowed. -/
def KernelRows.RelativeAt {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (y : Space H) (x : Space G)
    (y' : Space H) (x' : Space G) (v : ℂ) : Prop :=
  ∃ (d : C.Diagram y x) (d' : C.Diagram y' x'), OrdinaryContext.RelativeValue d d' v

open KernelRows

/-- The relative value relation is unchanged by independent square dilations
of its two pairs. In a context carrying roots and coroots compatibly, independence
of all diagram choices then implies homogeneity of the chosen absolute kernel
on the geometric rows. -/
def RelativeDilationStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H),
    (∀ y x y' x' v (a b : Fˣ),
      RelativeAt C (a ^ 2 • y) (a ^ 2 • x) (b ^ 2 • y') (b ^ 2 • x') v ↔
        RelativeAt C y x y' x' v) ∧
    (RelativeValueUniqueStatement.{0} → IsConnectedReductive G → IsConnectedReductive S →
      IsConnectedReductive H → C.CarriesRoots →
      ∀ D : OrdinaryData G H, OrdinaryGeometry C D → Homogeneous D)

end Langlands.Endoscopy.Tempered
