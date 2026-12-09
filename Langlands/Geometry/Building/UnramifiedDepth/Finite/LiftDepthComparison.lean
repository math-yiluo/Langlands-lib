import Langlands.Geometry.Building.UnramifiedDepth.Finite.ChartTranslation
import Langlands.Geometry.Building.UnramifiedDepth.Finite.LiftMatch
import Langlands.Geometry.Building.UnramifiedDepth.Finite.ScalarExtensionMaps

/-! # Transport of depth data between unramified apartment lifts -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Geometry.Building

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [upperAlg : Algebra (inertiaFixedField l) (inertiaFixedField F)]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom H.X.hom]
  {P : ParahoricBuildingData G} {Q : ParahoricBuildingData H}
  {t : P.UnramifiedComparisonTorus} {s : Q.UnramifiedComparisonTorus}
  (A : t.ApartmentLift) (B : s.ApartmentLift)

local notation "Kₗ" => inertiaFixedField l
local notation "Kꜰ" => inertiaFixedField F
local notation "Oₗ" => fixedFieldIntegers l
local notation "Oꜰ" => fixedFieldIntegers F
local notation "Ωₗ" => SeparableClosure l
local notation "Ωꜰ" => SeparableClosure F
local notation "G_K" => baseChanged F (inertiaFixedField F) G
local notation "H_L" => baseChanged l (inertiaFixedField l) H

variable [finiteAlg : Algebra l (inertiaFixedField F)]
  [upperTower : @IsScalarTower l (inertiaFixedField l) (inertiaFixedField F)
    inferInstance upperAlg.toSMul finiteAlg.toSMul]

private local instance source_isAffineHom : IsAffineHom (H_L).X.hom := by
  change IsAffineHom (Limits.pullback.snd H.X.hom (baseMap l Kₗ))
  infer_instance

private local instance target_isAffineHom : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F Kꜰ))
  infer_instance

private local instance source_torus_mono : Mono B.buildingData.i.hom.hom.left :=
  mono_of_isMaximalSplitTorus B.buildingData.isMaximalSplitTorus

private local instance target_torus_mono : Mono A.buildingData.i.hom.hom.left :=
  mono_of_isMaximalSplitTorus A.buildingData.isMaximalSplitTorus

private local instance baseChangedSource_isAffineHom :
    IsAffineHom (baseChanged Kₗ Kꜰ H_L).X.hom := by
  change IsAffineHom (Limits.pullback.snd (H_L).X.hom (baseMap Kₗ Kꜰ))
  exact MorphismProperty.pullback_snd (P := @IsAffineHom) _ _
    (source_isAffineHom (l := l) (H := H))

/-- The point and Lie maps induced by an upper coefficient comparison are
bijective and identify the depth data of the lifted points. -/
def IdentifiesLiftDepths (x : P.Apartment) (y : Q.Apartment)
    (f : rationalPoints H_L →* rationalPoints G_K)
    (d : GenericLie Oₗ H_L →+ GenericLie Oꜰ G_K) : Prop :=
  Function.Bijective f ∧ Function.Bijective d ∧ ∀ r : ℝ≥0,
    (B.buildingData.minimalCongruentMoyPrasad B.centralizer_isTorus (B.e y) r).map
        f =
      A.buildingData.minimalCongruentMoyPrasad A.centralizer_isTorus (A.e x) r ∧
    ∀ X : GenericLie Oₗ H_L,
      d X ∈
          (A.buildingData.moyPrasadDepthLie A.centralizer_isTorus (A.e x) r).toAddSubgroup ↔
        X ∈ (B.buildingData.moyPrasadDepthLie B.centralizer_isTorus (B.e y) r).toAddSubgroup

private theorem bijective_of_pointwise_eq {U V : Type*} {f g : U → V}
    (h : ∀ X, f X = g X) (hf : Function.Bijective f) : Function.Bijective g :=
  funext h ▸ hf

/-- A membership equivalence between Lie lattices also holds for their underlying
additive subgroups. -/
theorem mem_toAddSubgroup_iff_of_mem_iff
    {R S U W : Type u} [Ring R] [Ring S] [AddCommGroup U] [AddCommGroup W]
    [Module R U] [Module S W] {M : Submodule R U} {N : Submodule S W} {X : U} {Y : W}
    (h : X ∈ M ↔ Y ∈ N) : X ∈ M.toAddSubgroup ↔ Y ∈ N.toAddSubgroup :=
  h

set_option backward.isDefEq.respectTransparency true in
/-- The upper coefficient isomorphism identifies the depth data of a target
lift with those of a rational translate of a source lift. -/
theorem exists_identifiesLiftDepths_of_fieldIso
    (g : baseChanged Kₗ Kꜰ H_L ≅ G_K)
    (f₀ : baseChanged l Kꜰ H ⟶ G_K)
    (hg₀ : g.hom = (towerBaseChangeIso l Kₗ Kꜰ H).hom ≫ f₀)
    (hbij : Function.Bijective (algebraMap Kₗ Kꜰ))
    (horder : ∀ a : Kₗˣ, IntegerValuation.order (MaximalUnramified.valuation F)
      (Units.map (algebraMap Kₗ Kꜰ).toMonoidHom a) =
        IntegerValuation.order (MaximalUnramified.valuation l) a)
    (f : Ωₗ ≃+* Ωꜰ)
    (he : (algebraMap Kꜰ Ωꜰ).comp (algebraMap Kₗ Kꜰ) =
      f.toRingHom.comp (algebraMap Kₗ Ωₗ))
    (hval : ∀ z, algebraicExtensionAddValuation F Ωꜰ (f z) =
      algebraicExtensionAddValuation l Ωₗ z)
    (τ : (Kₗ ≃ₐ[l] Kₗ) → (Kꜰ ≃ₐ[F] Kꜰ))
    (ht : ∀ σ z,
      rationalPoints.map g.hom (rationalExtend Kₗ Kꜰ H_L (rationalConjugate l Kₗ H σ z)) =
        rationalConjugate F Kꜰ G (τ σ) (rationalPoints.map g.hom (rationalExtend Kₗ Kꜰ H_L z)))
    (x : P.Apartment) :
    ∃ (q : rationalPoints H) (y : Q.Apartment),
      let θ := (rationalPoints.map g.hom).comp (rationalExtend Kₗ Kꜰ H_L)
      (∃ (c : rationalPoints G_K) (a : B.buildingData.Apartment ≃ᵃ[ℝ] A.buildingData.Apartment)
        (E : B.buildingData.ReducedBuilding ≃ A.buildingData.ReducedBuilding),
        B.buildingData.apartment.IsChartIso A.buildingData.apartment θ c a E ∧
        E (B.buildingMap (q • Q.apartmentMap y)) = A.buildingMap (P.apartmentMap x)) ∧
      let p := rationalPoints.map f₀ (rationalExtend l Kꜰ H q)
      IdentifiesLiftDepths A B x y
        ((MulAut.conj (θ (rationalExtend l Kₗ H q))).toMonoidHom.comp θ)
        (upperLieMap l Kₗ Kꜰ (f₀ ≫ ((G_K).innerIso p).hom) Oₗ Oꜰ) := by
  let θ := (rationalPoints.map g.hom).comp (rationalExtend Kₗ Kꜰ H_L)
  have hθ : Function.Surjective θ := by
    let e := isoPointsEquiv g (Over.mk (𝟙 (Spec (CommRingCat.of Kꜰ))))
    have hs : Function.Surjective (rationalPoints.map g.hom) := e.surjective
    exact hs.comp (rationalExtend_bijective_of_bijective Kₗ Kꜰ H_L hbij).surjective
  have hν : ∃ t : Kₗˣ, IntegerValuation.order (MaximalUnramified.valuation l) t ≠ 0 := by
    obtain ⟨t, ht⟩ := MaximalUnramified.exists_order_eq_one l
    exact ⟨t, ht.trans_ne one_ne_zero⟩
  obtain ⟨c, _, a, E, _, hE⟩ := B.buildingData.exists_chartIso_of_fieldIso
    A.buildingData g hbij horder hν
  obtain ⟨q, y, hxy⟩ := exists_translated_liftPoint_of_chartIso A B θ hθ τ ht hE x
  have hpoint : E (B.buildingMap (q • Q.apartmentMap y)) = A.buildingMap (P.apartmentMap x) := by
    rw [B.buildingMap_smul, B.buildingMap_apartmentMap, A.buildingMap_apartmentMap]
    have hchart : E (B.buildingData.apartmentMap (B.e y)) =
        c • A.buildingData.apartmentMap (a (B.e y)) := by
      simpa only [one_smul, map_one, one_mul] using hE.map_smul_apartmentMap 1 (B.e y)
    rw [hE.map_smul_apartmentMap, mul_smul, ← hchart]
    exact hxy
  refine ⟨q, y, ⟨c, a, E, hE, hpoint⟩, ?_⟩
  let p := rationalPoints.map f₀ (rationalExtend l Kꜰ H q)
  have hp : θ (rationalExtend l Kₗ H q) = p := by
    change rationalPoints.map g.hom (rationalExtend Kₗ Kꜰ H_L (rationalExtend l Kₗ H q)) = p
    rw [hg₀, rationalPoints.map_comp_apply, towerBaseChangeIso_map_extend,
      relativeRationalExtend_extend]
  have hxy' : p • E (B.buildingData.apartmentMap (B.e y)) = A.buildingData.apartmentMap (A.e x) :=
    hp ▸ hxy
  let g' := g ≪≫ (G_K).innerIso p
  let f' := f₀ ≫ ((G_K).innerIso p).hom
  have hg' : g'.hom = (towerBaseChangeIso l Kₗ Kꜰ H).hom ≫ f' := by
    change g.hom ≫ ((G_K).innerIso p).hom = _
    rw [hg₀, Category.assoc]
  change IdentifiesLiftDepths A B x y
    ((MulAut.conj (θ (rationalExtend l Kₗ H q))).toMonoidHom.comp θ)
    (upperLieMap l Kₗ Kꜰ f' Oₗ Oꜰ)
  rw [hp]
  unfold IdentifiesLiftDepths
  have hθbij : Function.Bijective θ := scalarExtensionPointMap_bijective g hbij
  have hδeq (X : GenericLie Oₗ H_L) :
      scalarExtensionLieMap (k := Kₗ) (K := Kꜰ) (G := H_L) (H := G_K) g' Oₗ Oꜰ X =
        upperLieMap l Kₗ Kꜰ f' Oₗ Oꜰ X := by
    with_reducible_and_instances
      exact @scalarExtensionLieMap_upper_apply l Kₗ Kꜰ _ _ _ _ _ _ _
        H _ G_K _ f' Oₗ Oꜰ _ _ g' hg' X
  have hδbij : Function.Bijective (upperLieMap l Kₗ Kꜰ f' Oₗ Oꜰ) :=
    bijective_of_pointwise_eq hδeq (scalarExtensionLieMap_bijective g' Oₗ Oꜰ hbij)
  refine ⟨(MulAut.conj p).bijective.comp hθbij, hδbij, ?_⟩
  intro r
  have hCompare := @MaximalUnramified.BuildingData.map_depth_of_translated_chartIso
      F l _ _ _ _ _ _ _ _ _ H_L source_isAffineHom G_K target_isAffineHom
      B.buildingData A.buildingData g hbij horder f he hval
      B.centralizer_isTorus A.centralizer_isTorus c a E hE p (B.e y) (A.e x) hxy' r
  refine ⟨?_, ?_⟩
  · have hmap := @scalarExtensionPointMap_innerIso Kₗ Kꜰ _ _ _ H_L G_K g p
    change scalarExtensionPointMap g' = (MulAut.conj p).toMonoidHom.comp θ at hmap
    change (B.buildingData.minimalCongruentMoyPrasad B.centralizer_isTorus (B.e y) r).map
      ((MulAut.conj p).toMonoidHom.comp θ) =
      A.buildingData.minimalCongruentMoyPrasad A.centralizer_isTorus (A.e x) r
    rw [← hmap]
    exact hCompare.1
  · intro X
    have hmap := @map_comp_baseChangeMap_eq_upperLieMap l Kₗ Kꜰ _ _ _ _ _ _ _
      H _ G_K _ g'.hom f' Oₗ Oꜰ _ _ hg' X
    have hX := hCompare.2 X
    rw [hmap] at hX
    with_reducible_and_instances exact mem_toAddSubgroup_iff_of_mem_iff hX

end Langlands.Geometry.Building
