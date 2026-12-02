import WeilConjectures.CategoryTheory.DerivedCoyonedaEvaluation
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.MapDerivedCategory
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The cohomology of a right derived sections functor as morphisms in the derived category

Let `A` be a Grothendieck abelian category, `P` an object of `A`, and `G : A ⥤ ModuleCat R` an
additive functor whose underlying functor to abelian groups is `Hom(P, -)`. Then for every
complex `Y` and every integer `n`, the `n`-th cohomology of `RG(Y)` is, as an abelian group,
the group of morphisms `P[0] ⟶ Y[n]` in the derived category.
-/

noncomputable section

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Limits Opposite

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A]
  [HasDerivedCategory.{v} A] [HasDerivedCategory.{v} AddCommGrpCat.{v}]
  {R : Type v} [Ring R] [HasDerivedCategory.{v} (ModuleCat.{v} R)]
  (G : A ⥤ ModuleCat.{v} R) [G.Additive] (P : A)

/-- If the underlying functor to abelian groups of an additive functor `G` is `Hom(P, -)`, then
`Hⁿ(RG(Y))` is the group of morphisms `P[0] ⟶ Y[n]` in the derived category. -/
theorem nonempty_homology_rightDerivedFunctor_addEquiv
    (e : G ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat ≅ preadditiveCoyoneda.obj (op P))
    (Y : DerivedCategory A) (n : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj
        (G.rightDerivedFunctor.obj Y) ≃+
      ((DerivedCategory.singleFunctor A 0).obj P ⟶ (shiftFunctor (DerivedCategory A) n).obj Y)) := by
  obtain ⟨i⟩ := derived_coyoneda_evaluation P n
  let F := forget₂ (ModuleCat.{v} R) AddCommGrpCat
  let j : F.obj ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj
      (G.rightDerivedFunctor.obj Y)) ≅
      ((preadditiveCoyoneda.obj (op P)).rightDerivedFunctor ⋙
        DerivedCategory.homologyFunctor _ n).obj Y :=
    (F.mapDerivedCategoryHomologyFunctorIso n).app (G.rightDerivedFunctor.obj Y) ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso
        ((G.rightDerivedFunctorCompMapDerivedCategoryIso F).app Y).symm ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso ((Functor.rightDerivedFunctorNatIso e).app Y)
  exact ⟨(j ≪≫ (i.app Y).symm).addCommGroupIsoToAddEquiv⟩

end Langlands.CategoryTheory
