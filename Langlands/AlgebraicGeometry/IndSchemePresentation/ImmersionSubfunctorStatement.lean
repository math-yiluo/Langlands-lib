import Langlands.AlgebraicGeometry.IndSchemePresentation
import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! # Presentations of locally closed subfunctors -/

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.IndSchemePresentation

/-- Over a Noetherian base ring, a locally closed subfunctor of a functor with a sequential
presentation by schemes of finite type inherits such a presentation by locally closed
subschemes of the given stages. If `α : F' ⟶ F` is an immersion on affine tests and `P`
presents `F` with stages of finite type, then some presentation `P'` of `F'` with stages of
finite type comes with immersions `ι n` from its stages to those of `P`, through which `α` is
computed on points. -/
def ImmersionSubfunctorStatement : Prop :=
  ∀ {k : CommRingCat.{u}} [IsNoetherianRing k] {F F' : CommAlgCat.{u} k ⥤ Type v}
    (α : F' ⟶ F), IsImmersionOnAffines α → ∀ P : IndSchemePresentation F, P.FiniteType →
      ∃ (P' : IndSchemePresentation F') (ι : ∀ n, P'.X n ⟶ P.X n),
        (∀ n, IsImmersion (ι n).left) ∧
        (∀ n (A : CommAlgCat.{u} k) (y : (algSpec k).obj (Opposite.op A) ⟶ P'.X n),
          α.app A (P'.points n A y) = P.points n A (y ≫ ι n)) ∧
        P'.FiniteType

end Langlands.IndSchemePresentation
