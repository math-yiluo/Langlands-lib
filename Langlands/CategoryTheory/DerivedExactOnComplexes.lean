import Langlands.MathlibBase
import Langlands.CategoryTheory.DerivedFunctorOnComplexes
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Exact functors on localized complexes
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace Langlands.DerivedCone

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {LP : DerivedCategory C ⥤ DerivedCategory D} (e : LP ≅ P.mapDerivedCategory)
  (α : DerivedCategory.Qh ⋙ LP ≅
    P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)

/-- If `α` is the composite of an isomorphism `e : LP ≅ P.mapDerivedCategory` and the
factorization of `P.mapDerivedCategory` on the homotopy category, then `objQIso` is `e` followed
by the factorization of `P.mapDerivedCategory` on complexes. -/
theorem objQIso_hom_eq
    (h : Functor.whiskerLeft DerivedCategory.Qh e.hom ≫ P.mapDerivedCategoryFactorsh.hom = α.hom)
    (K : CochainComplex C ℤ) :
    (objQIso P LP α K).hom =
      e.hom.app (DerivedCategory.Q.obj K) ≫ P.mapDerivedCategoryFactors.hom.app K := by
  have hα : α.hom.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) =
      e.hom.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K)) ≫
        P.mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) :=
    (congr_app h _).symm
  have hn := e.hom.naturality ((DerivedCategory.quotientCompQhIso C).inv.app K)
  rw [objQIso_hom, hα, P.mapDerivedCategoryFactorsh_hom_app K]
  simp only [Category.assoc]
  rw [reassoc_of% hn]
  simp [Functor.mapHomotopyCategoryFactors, ← Functor.map_comp_assoc]

end Langlands.DerivedCone
