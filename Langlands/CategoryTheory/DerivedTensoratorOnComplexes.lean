import Langlands.MathlibBase
import Langlands.CategoryTheory.DerivedFunctorOnComplexes
import WeilConjectures.Algebra.Homology.HomotopyCategory.MapMonoidal
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.Monoidal

/-!
# Derived tensorators computed on complexes

Let `F : 𝒜 ⥤ 𝒮` be an additive monoidal functor between Grothendieck abelian monoidal categories
with functorial flat resolutions, and `LF : D(𝒜) ⥤ D(𝒮)` a monoidal functor computed by `F` on
the homotopy category (`α : Qh ⋙ LF ≅ F.mapHomotopyCategory ⋙ Qh`), for instance the left derived
functor of an exact functor. The module `Langlands.CategoryTheory.DerivedFunctorOnComplexes` gives
the isomorphisms `DerivedCone.objQIso F LF α K : LF (Q K) ≅ Q (F K)` for complexes `K`.

`objQIso_tensor_of_laxSquare` shows that the tensorator of `LF` at `(Q A, Q B)` is computed by
the tensorator of `F` on complexes: the tensor product of the isomorphisms at `A` and `B`, the
tensorator of `Q` and `Q` of the tensorator of `F` on complexes equal the tensorator of `LF`, `LF`
of the tensorator of `Q` and the isomorphism at `A ⊗ B`. Its hypothesis is the comonoidal form
of the same compatibility on the homotopy category, as weil-conjectures states it for derived
pullbacks (`leftDerivedUpperStarTensor_laxSquare`).

Auxiliary results: `Qh_map_quotient_map` (`Qh` after the quotient functor is `Q` on morphisms),
`μ_Q_eq_μ_Qh` (the tensorator of `Q` is that of `Qh`) and `objQIso_hom_eq_app` (the isomorphism
`objQIso` is a component of `α`).
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits MonoidalCategory DerivedCategory

namespace Langlands.DerivedTensorCone

section Localization

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- `Qh` of the image of a morphism of complexes in the homotopy category is its image under
`Q`. -/
theorem Qh_map_quotient_map {K L : CochainComplex C ℤ} (a : K ⟶ L) :
    Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map a) = Q.map a := by
  have h := quotientCompQhIso_hom_naturality a
  have hi (K : CochainComplex C ℤ) : (quotientCompQhIso C).hom.app K = 𝟙 _ := rfl
  rw [hi, hi] at h
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

end Localization

private theorem tensorator_aux {𝒞 : Type*} [Category* 𝒞] {P M M' T U V : 𝒞}
    {μL : P ⟶ M} {δL : M ⟶ P} {t : P ⟶ T} {μh : T ⟶ U} {q : U ⟶ V} {Lμ : M ⟶ M'}
    {a : M' ⟶ V} {d : V ⟶ U} (hμδ : μL ≫ δL = 𝟙 P) (hsq : δL ≫ t ≫ μh = Lμ ≫ a ≫ d)
    (hdq : d ≫ q = 𝟙 V) :
    t ≫ μh ≫ q = μL ≫ Lμ ≫ a := by
  calc t ≫ μh ≫ q = (μL ≫ δL) ≫ t ≫ μh ≫ q := by rw [hμδ, Category.id_comp]
    _ = μL ≫ (δL ≫ t ≫ μh) ≫ q := by simp only [Category.assoc]
    _ = μL ≫ Lμ ≫ a := by rw [hsq]; simp only [Category.assoc, hdq, Category.comp_id]

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{v} 𝒜]
  [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜] [MonoidalClosed 𝒜] [BraidedCategory 𝒜]
  {𝒮 : Type u'} [Category.{v'} 𝒮] [Abelian 𝒮] [IsGrothendieckAbelian.{v'} 𝒮]
  [MonoidalCategory 𝒮] [MonoidalPreadditive 𝒮] [MonoidalClosed 𝒮] [BraidedCategory 𝒮]

local instance hasColimitsOfSize_tensoratorOnComplexes_𝒜 : HasColimitsOfSize.{0, 0} 𝒜 :=
  hasColimitsOfSizeShrink 𝒜

local instance hasColimitsOfSize_tensoratorOnComplexes_𝒮 : HasColimitsOfSize.{0, 0} 𝒮 :=
  hasColimitsOfSizeShrink 𝒮

variable [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w'} 𝒮]
  [Abelian.HasFunctorialFlatResolution 𝒜] [Abelian.HasFunctorialFlatResolution 𝒮]

omit [HasDerivedCategory.{w'} 𝒮] [Abelian.HasFunctorialFlatResolution 𝒮] in
/-- The tensorator of `Q` at two complexes is the tensorator of `Qh` at their images in the
homotopy category. -/
theorem μ_Q_eq_μ_Qh (K L : CochainComplex 𝒜 ℤ) :
    Functor.LaxMonoidal.μ Q K L =
      Functor.LaxMonoidal.μ Qh ((HomotopyCategory.quotient 𝒜 (.up ℤ)).obj K)
        ((HomotopyCategory.quotient 𝒜 (.up ℤ)).obj L) := by
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (Functor.LaxMonoidal.μ Qh _ _ ≫ Qh.map (𝟙 _)) ≫ 𝟙 _ = _
  simp only [tensorHom_id, CategoryTheory.Functor.map_id, id_whiskerRight,
    Category.id_comp, Category.comp_id]
  rfl

variable (F : 𝒜 ⥤ 𝒮) [F.Additive] [F.Monoidal]
  [∀ j, PreservesColimitsOfShape
    (Discrete (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {j})) F]
  {LF : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒮}
  (α : Qh ⋙ LF ≅ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh)

omit [IsGrothendieckAbelian.{v} 𝒜] [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜]
  [MonoidalClosed 𝒜] [BraidedCategory 𝒜] [IsGrothendieckAbelian.{v'} 𝒮] [MonoidalCategory 𝒮]
  [MonoidalPreadditive 𝒮] [MonoidalClosed 𝒮] [BraidedCategory 𝒮]
  [Abelian.HasFunctorialFlatResolution 𝒜] [Abelian.HasFunctorialFlatResolution 𝒮] [F.Monoidal]
  [∀ j, PreservesColimitsOfShape
    (Discrete (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {j})) F] in
/-- The isomorphism `DerivedCone.objQIso F LF α K` is the component of `α` at the image of `K` in
the homotopy category. -/
theorem objQIso_hom_eq_app (K : CochainComplex 𝒜 ℤ) :
    (DerivedCone.objQIso F LF α K).hom =
      α.hom.app ((HomotopyCategory.quotient 𝒜 (.up ℤ)).obj K) := by
  have h₁ : (quotientCompQhIso 𝒜).inv.app K = 𝟙 _ := rfl
  have h₂ : (quotientCompQhIso 𝒮).hom.app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) = 𝟙 _ := rfl
  rw [DerivedCone.objQIso_hom, h₁, h₂]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

variable [hLF : LF.Monoidal]

/-- The tensorator of `LF` is computed on complexes by the tensorator of `F` on complexes, when
the comonoidal structure of `LF` is compatible with the comparison `α` and the comonoidal
structure of `F` on the homotopy category. -/
theorem objQIso_tensor_of_laxSquare
    (hsq : ∀ a b : HomotopyCategory 𝒜 (ComplexShape.up ℤ),
      Functor.OplaxMonoidal.δ LF (Qh.obj a) (Qh.obj b) ≫ (α.hom.app a ⊗ₘ α.hom.app b) ≫
          Functor.LaxMonoidal.μ Qh ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj a)
            ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj b) =
        LF.map (Functor.LaxMonoidal.μ Qh a b) ≫ α.hom.app (a ⊗ b) ≫
          Qh.map (Functor.OplaxMonoidal.δ (F.mapHomotopyCategory (ComplexShape.up ℤ)) a b))
    (A B : CochainComplex 𝒜 ℤ) :
    ((DerivedCone.objQIso F LF α A).hom ⊗ₘ (DerivedCone.objQIso F LF α B).hom) ≫
        Functor.LaxMonoidal.μ Q ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A)
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj B) ≫
        Q.map (Functor.LaxMonoidal.μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) A B) =
      Functor.LaxMonoidal.μ LF (Q.obj A) (Q.obj B) ≫ LF.map (Functor.LaxMonoidal.μ Q A B) ≫
        (DerivedCone.objQIso F LF α (A ⊗ B)).hom := by
  have hδq : Functor.OplaxMonoidal.δ (F.mapHomotopyCategory (ComplexShape.up ℤ))
        ((HomotopyCategory.quotient 𝒜 (.up ℤ)).obj A)
        ((HomotopyCategory.quotient 𝒜 (.up ℤ)).obj B) ≫
      (HomotopyCategory.quotient 𝒮 (.up ℤ)).map
        (Functor.LaxMonoidal.μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) A B) = 𝟙 _ := by
    change (HomotopyCategory.quotient 𝒮 (.up ℤ)).map
        (Functor.OplaxMonoidal.δ (F.mapHomologicalComplex (ComplexShape.up ℤ)) A B) ≫
      (HomotopyCategory.quotient 𝒮 (.up ℤ)).map
        (Functor.LaxMonoidal.μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) A B) = 𝟙 _
    rw [← Functor.map_comp, Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id]
  have hδ : Qh.map (Functor.OplaxMonoidal.δ (F.mapHomotopyCategory (ComplexShape.up ℤ))
        ((HomotopyCategory.quotient 𝒜 (.up ℤ)).obj A)
        ((HomotopyCategory.quotient 𝒜 (.up ℤ)).obj B)) ≫
      Q.map (Functor.LaxMonoidal.μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) A B) =
        𝟙 _ := by
    exact (congrArg (fun x => _ ≫ x) (Qh_map_quotient_map
        (Functor.LaxMonoidal.μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) A B))).symm.trans
      ((Qh.map_comp _ _).symm.trans ((congrArg Qh.map hδq).trans (Qh.map_id _)))
  rw [objQIso_hom_eq_app, objQIso_hom_eq_app, objQIso_hom_eq_app, μ_Q_eq_μ_Qh, μ_Q_eq_μ_Qh]
  exact tensorator_aux (Functor.Monoidal.μ_δ LF _ _) (hsq _ _) hδ

end Langlands.DerivedTensorCone
