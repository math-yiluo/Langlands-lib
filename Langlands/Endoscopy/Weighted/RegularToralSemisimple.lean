import Langlands.Endoscopy.Weighted.RegularToralOrbitClosed

/-! # The adjoint endomorphism of a geometrically regular toral Lie vector at zero -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme
open scoped GroupScheme.Lie.FieldLie

universe u

/-- For a geometrically regular toral rational Lie vector `x`, the endomorphism `ad x` is
annihilated by `X * N(X)` for a polynomial `N` over the ground field with `N(0) ≠ 0`. -/
def RegularToralSemisimpleStatement : Prop :=
  ∀ {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (x : Space G),
    IsRegularToral G x →
    ∃ N : Polynomial F, N.eval 0 ≠ 0 ∧
      LieAlgebra.ad F (Space G) x * Polynomial.aeval (LieAlgebra.ad F (Space G) x) N = 0

end Langlands.Endoscopy.Weighted.RationalLie
