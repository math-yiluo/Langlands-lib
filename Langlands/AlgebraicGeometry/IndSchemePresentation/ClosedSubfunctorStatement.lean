import Langlands.AlgebraicGeometry.IndSchemePresentation
import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersion

/-! # Presentations of closed subfunctors -/

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.IndSchemePresentation

/-- A closed subfunctor of a functor with a sequential presentation inherits a presentation
by closed subschemes of the given stages. If `α : F' ⟶ F` is a closed immersion on affine
tests and `P` presents `F`, then some presentation `P'` of `F'` comes with closed immersions
`ι n` from its stages to those of `P`, through which `α` is computed on points; it has
projective, respectively finite type, stages when `P` has. -/
def ClosedSubfunctorStatement : Prop :=
  ∀ {k : CommRingCat.{u}} {F F' : CommAlgCat.{u} k ⥤ Type v} (α : F' ⟶ F),
    IsClosedImmersionOnAffines α → ∀ P : IndSchemePresentation F,
      ∃ (P' : IndSchemePresentation F') (ι : ∀ n, P'.X n ⟶ P.X n),
        (∀ n, IsClosedImmersion (ι n).left) ∧
        (∀ n (A : CommAlgCat.{u} k) (y : (algSpec k).obj (Opposite.op A) ⟶ P'.X n),
          α.app A (P'.points n A y) = P.points n A (y ≫ ι n)) ∧
        (P.Projective → P'.Projective) ∧ (P.FiniteType → P'.FiniteType)

end Langlands.IndSchemePresentation
