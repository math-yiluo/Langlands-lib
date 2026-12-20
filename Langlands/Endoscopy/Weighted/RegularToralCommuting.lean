import Langlands.Endoscopy.Weighted.RegularToralOrbitClosed

/-! # Rational conjugates commuting with a geometrically regular toral Lie vector -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme MulAction
open scoped GroupScheme.Lie.FieldLie

universe u

/-- Only finitely many rational adjoint conjugates of a geometrically regular toral rational Lie
vector `x` commute with `x`. -/
def RegularToralCommutingFiniteStatement : Prop :=
  ∀ {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (x : Space G),
    IsRegularToral G x →
    {s : Space G | s ∈ orbit (rationalPoints G) x ∧ ⁅s, x⁆ = 0}.Finite

end Langlands.Endoscopy.Weighted.RationalLie
