import Langlands.Endoscopy.Tempered.OrdinaryDilationStatement
import Langlands.Endoscopy.Generic.RegularProducts
import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Common rank and three regular dilation exponents -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted.RationalLie
open LieKernel LieTrace Generic KernelRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- One ordinary diagram identifies the source rank with the sum of
the two factor ranks and determines all regular dilation exponents. -/
def OrderedDimensionsStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K]
    {G S H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    {C : OrdinaryContext K G S H} {y : Space H} {x : Space G}, C.Diagram y x →
    IsConnectedReductive G → IsConnectedReductive H →
    IsConnectedReductive L → IsConnectedReductive R →
    ∀ e : Space H ≃L[F] (Space L × Space R),
    (∀ a b, e ⁅a, b⁆ = (⁅(e a).1, (e b).1⁆, ⁅(e a).2, (e b).2⁆)) →
    let r := Module.finrank F (Cartan L (e y).1)
    let s := Module.finrank F (Cartan R (e y).2)
    Regular L (e y).1 ∧ Regular R (e y).2 ∧
    Module.finrank F (Cartan G x) = r + s ∧
    Module.finrank F (Space G) = orbitDim G x + (r + s) ∧
    Module.finrank F (Space L) = orbitDim L (e y).1 + r ∧
    Module.finrank F (Space R) = orbitDim R (e y).2 + s ∧
    (∀ z, Regular G z → orbitDim G z = orbitDim G x) ∧
    (∀ z, Regular L z → orbitDim L z = orbitDim L (e y).1) ∧
    (∀ z, Regular R z → orbitDim R z = orbitDim R (e y).2)

end Langlands.Endoscopy.Tempered
