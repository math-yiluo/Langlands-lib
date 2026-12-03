import Langlands.Correspondence.Laumon.RationalPointStalkModel
import Langlands.Correspondence.Laumon.PointUnitEnd
import Langlands.CategoryTheory.SpanThroughFunctor
import Langlands.Sheaf.PointSectionsExtendScalarsStatement
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralFlat
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.Compatibility
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategory

/-!
# Spanning of the rational stalk by the integral stalk

At a separably closed point the section comparison for `𝒪_L ⟶ L ⟶ ℚ̄_ℓ` implies that the images
of the integral stalk span the rational stalk cohomology. The change of coefficients is the
one defined on morphisms from the shifted unit in `PointStalkCoefficientChange`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl
open Langlands.CategoryTheory (MapGenerates)

variable {ℓ : ℕ} [Fact ℓ.Prime] {F : Type u} [Field F] [IsSepClosed F]
  (E : FiniteIntermediateField ℓ)

/-- The extension of scalars of each integral section generates the rational sections together
with precomposition by maps from the rational unit to the scalar extension of the integral unit. -/
theorem pointModExtendScalars_mapGenerates (hP : Langlands.Sheaf.PointSectionsExtendScalarsStatement.{u})
    (M : PointModIntegral ℓ F E) :
    MapGenerates (pointModExtendScalars ℓ F E) (𝟙_ (PointMod ℓ F))
      (𝟙_ (PointModIntegral ℓ F E)) M :=
  Langlands.CategoryTheory.mapGenerates_of_isIso_comparison (integersToULift ℓ E.1)
    (pointIntegersScalarsOp ℓ F E) (pointScalarsOp ℓ F) (pointModExtendScalars ℓ F E)
    (pointModExtendScalarsUnitIso ℓ F E) (pointModExtendScalarsUnitIso_inv_comp_map ℓ F E)
    (hP ℓ F E M)

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

set_option quotPrecheck false in
local notation "Λ₀" => Profinite.padicIntegersRingObj ℓ E.1
set_option quotPrecheck false in
local notation "Λ₁" => Profinite.continuousMapRingObj E.1
local notation "Λ₂" => Profinite.padicAlgClRingObj ℓ
set_option quotPrecheck false in
local notation "a₁" => padicIntegersRingObjToContinuousMapRingObj ℓ E
set_option quotPrecheck false in
local notation "a₂" => Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E
local notation "Y" => strictChartSpecial ι f

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- If the comparison maps on the integral-to-rational complexes are isomorphisms, the composite
change of coefficients has spanning image on the stalk at every separably closed point. -/
theorem coefficientChangeStalkSpans_of_isIso
    (hP : Langlands.Sheaf.PointSectionsExtendScalarsStatement.{u}) (n : ℤ)
    {C₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ₀ Y))}
    {C₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ₁ Y))}
    {C₂ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ₂ Y))}
    (c₁ : L(Mod.extendScalars (padicIntegersToPadicSubfield Y ℓ E)).obj C₀ ⟶ C₁)
    (c₂ : L(Mod.extendScalars (padicSubfieldRingObjToPadicAlgCl Y ℓ E)).obj C₁ ⟶ C₂)
    (x : Spec (.of F) ⟶ Y) [IsIso c₁] [IsIso c₂] :
    CoefficientChangeStalkSpans a₁ a₂ n c₁ c₂ x := by
  let P₀ := L((x)^*⟦Λ₀⟧).obj C₀
  let P₁ := L((x)^*⟦Λ₁⟧).obj C₁
  let P₂ := L((x)^*⟦Λ₂⟧).obj C₂
  let F₁ := Mod.extendScalars (padicIntegersToPadicSubfield (Spec (.of F)) ℓ E)
  let F₂ := Mod.extendScalars (padicSubfieldRingObjToPadicAlgCl (Spec (.of F)) ℓ E)
  let T₁ := F₁.leftDerivedFunctor
  let T₂ := F₂.leftDerivedFunctor
  let T := T₁ ⋙ T₂
  let H₀ := DerivedCategory.homologyFunctor (PointModIntegral ℓ F E) n
  let H := DerivedCategory.homologyFunctor (PointMod ℓ F) n
  let ν : T ⋙ H ≅ H₀ ⋙ pointModExtendScalars ℓ F E :=
    Functor.isoWhiskerLeft T₁ (F₂.leftDerivedFunctorHomologyFunctorIso n).symm ≪≫
      Functor.isoWhiskerRight (F₁.leftDerivedFunctorHomologyFunctorIso n).symm F₂
  let U₀ := L((toSpecZ (Spec (.of F)))^*⟦Λ₀⟧).obj (specZUnitShift Λ₀ n)
  let U := L((toSpecZ (Spec (.of F)))^*⟦Λ₂⟧).obj (specZUnitShift Λ₂ n)
  let ε₁ := pointUnitShiftExtendScalars (F := F) a₁ n
  let ε₂ := pointUnitShiftExtendScalars (F := F) a₂ n
  let ε : U ⟶ T.obj U₀ := ε₂ ≫ T₂.map ε₁
  have : IsIso ε := by dsimp only [ε]; infer_instance
  let d₁ : T₁.obj P₀ ≅ P₁ :=
    (derivedUpperStarExtendScalarsIso a₁ x).app C₀ ≪≫ L((x)^*⟦Λ₁⟧).mapIso (asIso c₁)
  let d₂ : T₂.obj P₁ ≅ P₂ :=
    (derivedUpperStarExtendScalarsIso a₂ x).app C₁ ≪≫ L((x)^*⟦Λ₂⟧).mapIso (asIso c₂)
  let d : T.obj P₀ ≅ P₂ := T₂.mapIso d₁ ≪≫ d₂
  let e₀ := pointSectionsHomEquiv Λ₀ n P₀
  let e := pointSectionsHomEquiv Λ₂ n P₂
  have hchange (y : pointStalkCohomology Λ₀ f C₀ x n) :
      e (coefficientChangeStalk a₂ f n c₂ x (coefficientChangeStalk a₁ f n c₁ x y)) =
        ε ≫ T.map (e₀ y) ≫ d.hom := by
    refine (pointSectionsHomEquiv_coefficientChangeStalk a₂ f n c₂ x _).trans ?_
    refine (congrArg (coefficientChangeHom a₂ f n c₂ x)
      (pointSectionsHomEquiv_coefficientChangeStalk a₁ f n c₁ x y)).trans ?_
    simp only [coefficientChangeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ε, ε₁, ε₂, T, T₁, T₂,
      F₁, F₂, e₀, P₀, d, d₁, d₂, Functor.comp_map, Functor.map_comp, Iso.trans_hom,
      Functor.mapIso_hom, Iso.app_hom, asIso_hom, Category.assoc]
  have hgen : MapGenerates (pointModExtendScalars ℓ F E) (H.obj U) (H₀.obj U₀) (H₀.obj P₀) :=
    (pointModExtendScalars_mapGenerates E hP (H₀.obj P₀)).of_iso
      (homologyPointUnitIso (F := F) Λ₂ n) (homologyPointUnitIso (F := F) Λ₀ n)
  have hinj : Function.Injective (fun w : U ⟶ T.obj P₀ ↦ H.map w) :=
    (homologyFunctor_map_bijective_pointUnit Λ₂ n (T.obj P₀)).1
  intro v
  obtain ⟨S, hS⟩ := Langlands.CategoryTheory.exists_eq_sum_comp_map_of_mapGenerates_of_iso
    T H₀ H (pointModExtendScalars ℓ F E) ν ε d
    (homologyFunctor_map_bijective_pointUnit Λ₀ n P₀).2
    (fun _ _ h ↦ hinj h)
    (homologyFunctor_map_bijective_pointUnit Λ₂ n U).2 hgen (e v)
  choose s hs using exists_eq_pointUnitScalar (F := F) Λ₂ n
  apply Langlands.CategoryTheory.exists_finset_sum_smul_of_exists_multiset
    (fun y ↦ coefficientChangeStalk a₂ f n c₂ x (coefficientChangeStalk a₁ f n c₁ x y))
  refine ⟨S.map fun p ↦ (s p.1, e₀.symm p.2), e.injective ?_⟩
  rw [map_multiset_sum, Multiset.map_map, Multiset.map_map, hS]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  simp only [Function.comp_apply]
  exact (congrArg (fun g ↦ g ≫ ε ≫ T.map p.2 ≫ d.hom) (hs p.1)).trans
    ((congrArg (fun z ↦ pointUnitScalar (Λ := Λ₂) n (s p.1) ≫ z)
      ((hchange (e₀.symm p.2)).trans (congrArg (fun z ↦ ε ≫ T.map z ≫ d.hom)
        (e₀.apply_symm_apply p.2)))).symm.trans
      (pointSectionsHomEquiv_smul Λ₂ n P₂ _ _).symm)

end Langlands.Henniart.Laumon
