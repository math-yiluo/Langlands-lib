import Langlands.Ngo.Nonstandard.CapMapDerived
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategoryCounit

/-! # Cross products and the counit of an exact left derived functor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

universe u v w u' v' w'
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Functor.LaxMonoidal
open DerivedCategory

namespace Langlands.Ngo.Nonstandard.CapDerived

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    [IsGrothendieckAbelian.{v} C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalClosed C] [BraidedCategory C] [Abelian.HasFunctorialFlatResolution C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local notation "CF" => F.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "LF" => F.leftDerivedFunctor
local notation "U" => HomotopyCategory.quotient C (ComplexShape.up ℤ)

/-- The comparison of the derived functor on a localized model with the
localization of the termwise image. -/
def leftModel : Q ⋙ LF ≅ CF ⋙ Q :=
  Functor.isoWhiskerLeft Q F.leftDerivedFunctorIsoMapDerivedCategory ≪≫
    F.mapDerivedCategoryFactors

theorem leftModel_hom (P : CochainComplex C ℤ) :
    (leftModel F).hom.app P = F.leftDerivedFunctorCounit.app ((U).obj P) := by
  have h : F.mapDerivedCategoryFactorsh.hom.app ((U).obj P) =
      F.mapDerivedCategoryFactors.hom.app P := by
    rw [Functor.mapDerivedCategoryFactorsh_hom_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← Functor.leftDerivedFunctorIsoMapDerivedCategory_hom_app_Qh, h]
  rfl

theorem left_comparesHomology :
    ComparesHomology F LF (leftModel F) F.leftDerivedFunctorHomologyFunctorIso := by
  intro P m
  dsimp only [compareModel, Functor.leftDerivedFunctorHomologyFunctorIso,
    leftModel, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [Functor.mapDerivedCategoryHomologyFunctorIso_hom_app_Q, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc (homologyFunctor D m)
      (F.leftDerivedFunctorIsoMapDerivedCategory.inv.app (Q.obj P)),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

private theorem tensor_quotient (P K : CochainComplex C ℤ) :
    μ Q P K = μ Qh ((U).obj P) ((U).obj K) := by
  let d := quotientCompQhIso C
  change (d.inv.app P ⊗ₘ d.inv.app K) ≫ (μ Qh ((U).obj P) ((U).obj K) ≫
    Qh.map (μ U P K)) ≫ d.hom.app (P ⊗ K) = _
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, id_tensorHom_id, Category.id_comp]

variable [IsGrothendieckAbelian.{v'} D] [MonoidalCategory D] [MonoidalPreadditive D]
    [MonoidalClosed D] [BraidedCategory D] [Abelian.HasFunctorialFlatResolution D]
    [F.Monoidal] [∀ k, PreservesColimitsOfShape
      (Discrete (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {k})) F]
    [F.leftDerivedFunctor.Monoidal]

/-- A square for the counit in the homotopy category suffices to transport
the derived cross product by an exact functor. -/
theorem left_map_product (ht : ∀ (P K : CochainComplex C ℤ),
    Functor.OplaxMonoidal.δ LF (Q.obj P) (Q.obj K) ≫
      (F.leftDerivedFunctorCounit.app ((U).obj P) ⊗ₘ
        F.leftDerivedFunctorCounit.app ((U).obj K)) ≫
      μ Qh ((HomotopyCategory.quotient D (.up ℤ)).obj ((CF).obj P))
        ((HomotopyCategory.quotient D (.up ℤ)).obj ((CF).obj K)) =
    (LF).map (μ Qh ((U).obj P) ((U).obj K)) ≫
      F.leftDerivedFunctorCounit.app ((U).obj (P ⊗ K)) ≫ Q.map (F.mapCochainComplexμIso P K).inv)
    (i j n : ℤ) (h : i + j = n) (A B : DerivedCategory C) :
    ((F.leftDerivedFunctorHomologyFunctorIso i).hom.app A ⊗ₘ
      (F.leftDerivedFunctorHomologyFunctorIso j).hom.app B) ≫
      product i j n h ((LF).obj A) ((LF).obj B) ≫ (homologyFunctor D n).map (μ LF A B) =
    μ F ((homologyFunctor C i).obj A) ((homologyFunctor C j).obj B) ≫
      F.map (product i j n h A B) ≫ (F.leftDerivedFunctorHomologyFunctorIso n).hom.app (A ⊗ B) := by
  refine map_product F LF (leftModel F) F.leftDerivedFunctorHomologyFunctorIso i j n h
    (left_comparesHomology F) ?_ A B
  intro P K
  apply (cancel_epi (Functor.OplaxMonoidal.δ LF (Q.obj P) (Q.obj K))).mp
  rw [Functor.Monoidal.δ_μ_assoc, leftModel_hom, leftModel_hom, leftModel_hom,
    tensor_quotient, tensor_quotient, reassoc_of% (ht P K), ← Q.map_comp,
    Iso.inv_hom_id, Q.map_id]
  erw [Category.comp_id]

end Langlands.Ngo.Nonstandard.CapDerived
