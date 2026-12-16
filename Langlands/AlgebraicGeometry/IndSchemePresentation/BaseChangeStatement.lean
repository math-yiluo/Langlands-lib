import Langlands.AlgebraicGeometry.IndSchemePresentation
import Langlands.GroupScheme.SmoothNormalizer.BaseChange

/-! # Base change of sequential presentations -/

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.IndSchemePresentation

/-- A sequential presentation is compatible with change of base ring. For a ring map
`k → k'`, a presentation `P` of a functor `F` on commutative `k`-algebras gives a presentation
of the restriction of `F` to commutative `k'`-algebras whose stages are the base changes of the
stages of `P` along `Spec k' → Spec k`. The new stages are projective, respectively of finite
type, when those of `P` are. -/
def BaseChangeStatement : Prop :=
  ∀ (k k' : Type u) [CommRing k] [CommRing k'] [Algebra k k']
    {F : CommAlgCat.{u} (CommRingCat.of k) ⥤ Type v} (P : IndSchemePresentation F),
      ∃ P' : IndSchemePresentation
          (GroupScheme.SmoothNormalizer.res (CommAlgCat.of (CommRingCat.of k) k') ⋙ F),
        (∀ n, Nonempty (P'.X n ≅
          (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj (P.X n))) ∧
        (P.Projective → P'.Projective) ∧ (P.FiniteType → P'.FiniteType)

end Langlands.IndSchemePresentation
