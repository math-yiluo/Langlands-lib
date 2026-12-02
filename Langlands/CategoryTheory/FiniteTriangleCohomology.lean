import Langlands.MathlibBase
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated

/-!
# Finiteness in the cohomology sequence of a triangle

Finiteness at the ends of an exact sequence of three modules implies finiteness at the
middle term. Two applications are the three-term parts of the cohomology sequence of a
distinguished triangle around the third vertex and around the shifted first vertex.
-/

universe v w

open CategoryTheory

namespace Langlands.CategoryTheory

/-- In an exact sequence `X₁ ⟶ X₂ ⟶ X₃` of modules with `X₁` and `X₃` finite, `X₂` is finite. -/
theorem finite_X₂_of_exact {R : Type*} [Ring R] {S : ShortComplex (ModuleCat R)} (hS : S.Exact)
    (h₁ : Finite S.X₁) (h₃ : Finite S.X₃) : Finite S.X₂ := by
  rw [ShortComplex.moduleCat_exact_iff] at hS
  rw [AddMonoidHom.finite_iff_finite_ker_range S.g.hom.toAddMonoidHom]
  refine ⟨Finite.of_surjective (fun a : S.X₁ => (⟨S.f a, S.moduleCat_zero_apply a⟩ :
    S.g.hom.toAddMonoidHom.ker)) ?_, inferInstance⟩
  rintro ⟨b, hb⟩
  obtain ⟨a, ha⟩ := hS b hb
  exact ⟨a, Subtype.ext ha⟩

variable {R : Type*} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- For a distinguished triangle `T₁ ⟶ T₂ ⟶ T₃ ⟶ T₁[1]` of complexes of modules, `Hⁿ(T₃)` is
finite when `Hⁿ(T₂)` and `Hⁿ⁺¹(T₁)` are. -/
theorem finite_homology_obj₃_of_distTriang (T : Pretriangulated.Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distTriang (DerivedCategory (ModuleCat.{v} R))) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)
    (h₂ : Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n₀).obj T.obj₂))
    (h₁ : Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n₁).obj T.obj₁)) :
    Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n₀).obj T.obj₃) :=
  finite_X₂_of_exact (DerivedCategory.HomologySequence.exact₃ T hT n₀ n₁ h) h₂ h₁

/-- For a distinguished triangle `T₁ ⟶ T₂ ⟶ T₃ ⟶ T₁[1]` of complexes of modules, `Hⁿ⁺¹(T₁)` is
finite when `Hⁿ(T₃)` and `Hⁿ⁺¹(T₂)` are. -/
theorem finite_homology_obj₁_of_distTriang (T : Pretriangulated.Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distTriang (DerivedCategory (ModuleCat.{v} R))) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)
    (h₃ : Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n₀).obj T.obj₃))
    (h₂ : Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n₁).obj T.obj₂)) :
    Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n₁).obj T.obj₁) :=
  finite_X₂_of_exact (DerivedCategory.HomologySequence.exact₁ T hT n₀ n₁ h) h₃ h₂

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  [Abelian.HasKInjectiveResolutions C] (G : C ⥤ ModuleCat.{v} R) [G.Additive]

/-- For a distinguished triangle `T₁ ⟶ T₂ ⟶ T₃ ⟶ T₁[1]` and an additive functor `G` to modules,
`Hⁿ(RG(T₃))` is finite when `Hⁿ(RG(T₂))` and `Hⁿ⁺¹(RG(T₁))` are. -/
theorem finite_homology_rightDerivedFunctor_obj₃_of_distTriang
    (T : Pretriangulated.Triangle (DerivedCategory C)) (hT : T ∈ distTriang (DerivedCategory C))
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)
    (h₂ : Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n₀).obj
      (G.rightDerivedFunctor.obj T.obj₂)))
    (h₁ : Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n₁).obj
      (G.rightDerivedFunctor.obj T.obj₁))) :
    Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n₀).obj
      (G.rightDerivedFunctor.obj T.obj₃)) :=
  finite_homology_obj₃_of_distTriang _ (G.rightDerivedFunctor.map_distinguished T hT) n₀ n₁ h h₂ h₁

/-- For a distinguished triangle `T₁ ⟶ T₂ ⟶ T₃ ⟶ T₁[1]` and an additive functor `G` to modules,
`Hⁿ⁺¹(RG(T₁))` is finite when `Hⁿ(RG(T₃))` and `Hⁿ⁺¹(RG(T₂))` are. -/
theorem finite_homology_rightDerivedFunctor_obj₁_of_distTriang
    (T : Pretriangulated.Triangle (DerivedCategory C)) (hT : T ∈ distTriang (DerivedCategory C))
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)
    (h₃ : Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n₀).obj
      (G.rightDerivedFunctor.obj T.obj₃)))
    (h₂ : Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n₁).obj
      (G.rightDerivedFunctor.obj T.obj₂))) :
    Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n₁).obj
      (G.rightDerivedFunctor.obj T.obj₁)) :=
  finite_homology_obj₁_of_distTriang _ (G.rightDerivedFunctor.map_distinguished T hT) n₀ n₁ h h₃ h₂

end Langlands.CategoryTheory
