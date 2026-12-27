import Langlands.Ngo.Nonstandard.CapMapCycles
import Langlands.Ngo.Nonstandard.CapDerived

/-! # Transport of derived cross products by comparison on cochain models -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u v w u' v' w'
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Functor.LaxMonoidal
open DerivedCategory

namespace Langlands.Ngo.Nonstandard.CapDerived

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (G : DerivedCategory C ⥤ DerivedCategory D)
    (e : Q ⋙ G ≅ F.mapHomologicalComplex (.up ℤ) ⋙ Q)
    (τ : ∀ m, homologyFunctor C m ⋙ F ≅ G ⋙ homologyFunctor D m)

local notation "CF" => F.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "HC" => homologyFunctor C
local notation "HD" => homologyFunctor D

/-- Compare the cohomology of a cochain model after applying `F` with
cohomology after localizing the mapped model. -/
def compareModel (P : CochainComplex C ℤ) (m : ℤ) :
    F.obj ((HC m).obj (Q.obj P)) ⟶ (HD m).obj (Q.obj ((CF).obj P)) :=
  (τ m).hom.app (Q.obj P) ≫ (HD m).map (e.hom.app P)

/-- The comparison of cohomologies agrees with the cochain comparison on models. -/
def ComparesHomology {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (G : DerivedCategory C ⥤ DerivedCategory D)
    (e : Q ⋙ G ≅ F.mapHomologicalComplex (.up ℤ) ⋙ Q)
    (τ : ∀ m, homologyFunctor C m ⋙ F ≅ G ⋙ homologyFunctor D m) : Prop :=
  ∀ (P : CochainComplex C ℤ) (m : ℤ),
    compareModel F G e τ P m ≫ (homologyFunctorFactors D m).hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
      (F.mapHomologicalComplexHomologyIso (.up ℤ) m).hom.app P =
        F.map ((homologyFunctorFactors C m).hom.app P)

omit [F.Additive] [F.PreservesHomology] in
private theorem naturality (m : ℤ) {A B : DerivedCategory C} (a : A ⟶ B) :
    (τ m).hom.app A ≫ (HD m).map (G.map a) =
      F.map ((HC m).map a) ≫ (τ m).hom.app B :=
  ((τ m).hom.naturality a).symm

omit [F.PreservesHomology] in
private theorem model_map (m : ℤ) {A : DerivedCategory C} {P : CochainComplex C ℤ}
    (a : A ⟶ Q.obj P) :
    (τ m).hom.app A ≫ (HD m).map (G.map a ≫ e.hom.app P) =
      F.map ((HC m).map a) ≫ compareModel F G e τ P m := by
  rw [Functor.map_comp, ← Category.assoc, naturality, Category.assoc, compareModel]

variable [IsGrothendieckAbelian.{v} C] [IsGrothendieckAbelian.{v'} D]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
    [F.Monoidal] [∀ k, PreservesColimitsOfShape
      (Discrete (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {k})) F]
    (i j n : ℤ) (h : i + j = n)

@[reassoc]
private theorem representative_fac (P K : CochainComplex C ℤ) :
    representative i j n h P K ≫ (homologyFunctorFactors C n).hom.app (P ⊗ K) =
      ((homologyFunctorFactors C i).hom.app P ⊗ₘ (homologyFunctorFactors C j).hom.app K) ≫
        CapCycles.product P K i j n h := by
  rw [representative, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]

/-- Transport the product of two models before imposing any comparison
between the two derived tensor products. -/
@[reassoc]
theorem map_representative (hc : ComparesHomology F G e τ) (P K : CochainComplex C ℤ) :
    (compareModel F G e τ P i ⊗ₘ compareModel F G e τ K j) ≫
      representative i j n h ((CF).obj P) ((CF).obj K) ≫
      (HD n).map (Q.map (F.mapCochainComplexμIso P K).hom) =
    μ F ((HC i).obj (Q.obj P)) ((HC j).obj (Q.obj K)) ≫
      F.map (representative i j n h P K) ≫ compareModel F G e τ (P ⊗ K) n := by
  apply (cancel_mono ((homologyFunctorFactors D n).hom.app ((CF).obj (P ⊗ K)) ≫
    (F.mapHomologicalComplexHomologyIso (.up ℤ) n).hom.app (P ⊗ K))).mp
  simp only [Category.assoc]
  rw [homologyFunctorFactors_hom_naturality_assoc, representative_fac_assoc,
    CapCycles.map_product, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc,
    hc P i, hc K j, hc (P ⊗ K) n, ← F.map_comp, representative_fac]
  erw [μ_natural_assoc, F.map_comp]
  rfl

variable [Abelian.HasFunctorialFlatResolution C] [Abelian.HasFunctorialFlatResolution D]

private theorem test_model (hc : ComparesHomology F G e τ)
    {A B : DerivedCategory C} {P K : CochainComplex C ℤ}
    (a : A ⟶ Q.obj P) (b : B ⟶ Q.obj K) :
    ((τ i).hom.app A ⊗ₘ (τ j).hom.app B) ≫ product i j n h (G.obj A) (G.obj B) ≫
      (HD n).map ((G.map a ≫ e.hom.app P) ⊗ₘ (G.map b ≫ e.hom.app K)) ≫
      (HD n).map (μ Q ((CF).obj P) ((CF).obj K)) ≫
      (HD n).map (Q.map (F.mapCochainComplexμIso P K).hom) =
    μ F ((HC i).obj A) ((HC j).obj B) ≫ F.map (product i j n h A B) ≫
      F.map ((HC n).map (a ⊗ₘ b)) ≫ F.map ((HC n).map (μ Q P K)) ≫
      compareModel F G e τ (P ⊗ K) n := by
  have h₁ := computes i j n h (G.obj A) (G.obj B) ((CF).obj P) ((CF).obj K)
    (G.map a ≫ e.hom.app P) (G.map b ≫ e.hom.app K)
  have h₂ := congrArg F.map (computes i j n h A B P K a b)
  simp only [Functor.map_comp] at h₂
  rw [reassoc_of% h₁, reassoc_of% h₂, tensorHom_comp_tensorHom_assoc,
    model_map, model_map, ← tensorHom_comp_tensorHom, Category.assoc,
    map_representative F G e τ i j n h hc, μ_natural_assoc]

private theorem flat_models (A B : DerivedCategory C) :
    ∃ (P K : CochainComplex C ℤ) (_ : A ≅ Q.obj P) (_ : B ≅ Q.obj K), IsIso (μ Q P K) := by
  obtain ⟨P, p, hp, _, hP⟩ := CochainComplex.exists_quasiIso_flat_kFlat (Q.objPreimage A)
  have := (isIso_Q_map_iff_quasiIso C p).2 hp
  refine ⟨P, Q.objPreimage B, (asIso (Q.map p) ≪≫ Q.objObjPreimageIso A).symm,
    (Q.objObjPreimageIso B).symm, ?_⟩
  let U := HomotopyCategory.quotient C (.up ℤ)
  have hp' : (HomotopyCategory.quasiIso C (.up ℤ)).kFlat (U.obj P) :=
    (HomotopyCategory.kFlat_quotient_obj_iff _).2 hP
  let K := Q.objPreimage B
  have h : IsIso (μ Qh (U.obj P) (U.obj K)) :=
    DerivedMonoidal.isIso_counit_app_app_of_kFlat_left Qh _ _ _ hp'
  let d := quotientCompQhIso C
  change IsIso ((d.inv.app P ⊗ₘ d.inv.app K) ≫
    (μ Qh (U.obj P) (U.obj K) ≫ Qh.map (μ U P K)) ≫ d.hom.app (P ⊗ K))
  infer_instance

variable [G.LaxMonoidal]

/-- Transport of the derived cross product. The two input squares concern only
the localization of cochain models, with no flatness required of the inputs. -/
@[reassoc]
theorem map_product (hc : ComparesHomology F G e τ)
    (ht : ∀ (P K : CochainComplex C ℤ),
      μ G (Q.obj P) (Q.obj K) ≫ G.map (μ Q P K) ≫ e.hom.app (P ⊗ K) =
        (e.hom.app P ⊗ₘ e.hom.app K) ≫ μ Q ((CF).obj P) ((CF).obj K) ≫
          Q.map (F.mapCochainComplexμIso P K).hom)
    (A B : DerivedCategory C) :
    ((τ i).hom.app A ⊗ₘ (τ j).hom.app B) ≫ product i j n h (G.obj A) (G.obj B) ≫
      (HD n).map (μ G A B) =
    μ F ((HC i).obj A) ((HC j).obj B) ≫ F.map (product i j n h A B) ≫
      (τ n).hom.app (A ⊗ B) := by
  obtain ⟨P, K, a, b, hμ⟩ := flat_models A B
  apply (cancel_mono ((HD n).map (G.map (a.hom ⊗ₘ b.hom)) ≫
    (HD n).map (G.map (μ Q P K)) ≫ (HD n).map (e.hom.app (P ⊗ K)))).mp
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc (HD n), ← μ_natural, Functor.map_comp, Category.assoc,
    ← Functor.map_comp (HD n) (G.map (μ Q P K)), ← Functor.map_comp (HD n) (μ G _ _),
    ht, Functor.map_comp, Functor.map_comp, ← Functor.map_comp_assoc (HD n),
    tensorHom_comp_tensorHom]
  have e₁ := naturality F G τ n (a.hom ⊗ₘ b.hom)
  rw [reassoc_of% e₁, model_map F G e τ n (μ Q P K)]
  exact test_model F G e τ i j n h hc a.hom b.hom

end Langlands.Ngo.Nonstandard.CapDerived
