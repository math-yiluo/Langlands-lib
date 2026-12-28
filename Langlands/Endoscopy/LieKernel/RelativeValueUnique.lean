import Langlands.Endoscopy.LieKernel.OrdinaryRoots

/-! # Independence of the ordinary relative Lie algebra transfer factor -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- In an ordinary context carrying roots and coroots compatibly, relative values
for the same two pairs agree even when diagrams and auxiliary data vary. -/
def RelativeValueUniqueStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] (G S H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom],
    IsConnectedReductive G → IsConnectedReductive S → IsConnectedReductive H →
    ∀ C : OrdinaryContext K G S H, C.CarriesRoots →
    ∀ (y : Space H) (x : Space G) (y' : Space H) (x' : Space G)
      (d e : C.Diagram y x) (d' e' : C.Diagram y' x') (v w : ℂ),
      OrdinaryContext.RelativeValue d d' v → OrdinaryContext.RelativeValue e e' w → v = w

end Langlands.Endoscopy.LieKernel
