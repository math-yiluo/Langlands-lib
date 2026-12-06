import Langlands.CategoryTheory.MappingConeTensorTriangle

/-!
# Mapping cones tensored with the unit complex

For a morphism `φ : K ⟶ L` of cochain complexes in a Grothendieck abelian closed braided monoidal
category whose tensor product is additive in each variable,
the isomorphism `mapBifunctorMappingCone₁Iso φ 𝟙 : cone(φ) ⊗ 𝟙 ≅ cone(φ ⊗ 𝟙)`, followed by the
map of mapping cones of the right unitors of `K` and `L`, is the right unitor of the mapping cone of
`φ`; the inverse right unitor is the map of mapping cones of the inverse right unitors followed by
the inverse of that isomorphism (`rightUnitor_inv_mappingCone`, `rightUnitor_hom_mappingCone`). If moreover
`C` has a derived category and functorial flat resolutions, then in the derived category the third
component of the morphism of triangles `tensorMappingConeTriangleHom φ 𝟙` satisfies the
unit law of the localization functor `Q` (`tensorMappingConeTriangleHom_unit_hom₃`).
-/

noncomputable section

universe w v u

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace Langlands.DerivedTensorCone

open DerivedCategory CochainComplex HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C]

local instance hasColimitsOfSize_mappingConeTensorUnit : HasColimitsOfSize.{0, 0} C :=
  hasColimitsOfSizeShrink C

variable [HasDerivedCategory.{w} C] [MonoidalClosed C] [BraidedCategory C]
  [Abelian.HasFunctorialFlatResolution C]

variable {K L : CochainComplex C ℤ} (φ : K ⟶ L)

omit [HasDerivedCategory C] [Abelian.HasFunctorialFlatResolution C] in
/-- Naturality of the inverse right unitor of cochain complexes along `φ`, with `φ ⊗ 𝟙` written
as `mapBifunctorMap`. -/
theorem rightUnitor_inv_comm :
    φ ≫ (ρ_ L).inv = (ρ_ K).inv ≫
      mapBifunctorMap φ (𝟙 (𝟙_ (CochainComplex C ℤ))) (curriedTensor C) (.up ℤ) :=
  rightUnitor_inv_naturality φ

omit [HasDerivedCategory C] [Abelian.HasFunctorialFlatResolution C] in
/-- The inverse right unitor of the mapping cone of `φ` is the map of mapping cones of the inverse
right unitors of `K` and `L`, followed by the inverse of the isomorphism
`mapBifunctorMappingCone₁Iso φ 𝟙 : cone(φ) ⊗ 𝟙 ≅ cone(φ ⊗ 𝟙)`. -/
theorem rightUnitor_inv_mappingCone :
    (ρ_ (mappingCone φ)).inv =
      mappingCone.map φ (mapBifunctorMap φ (𝟙 (𝟙_ (CochainComplex C ℤ))) (curriedTensor C) (.up ℤ))
          (ρ_ K).inv (ρ_ L).inv (rightUnitor_inv_comm φ) ≫
        (mapBifunctorMappingCone₁Iso φ (𝟙_ (CochainComplex C ℤ)) (curriedTensor C)).inv := by
  ext n
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  · rw [HomologicalComplex.comp_f]
    have h1 : (mappingCone.inl φ).v (n + 1) n (by omega) ≫
        (mappingCone.map φ
          (mapBifunctorMap φ (𝟙 (𝟙_ (CochainComplex C ℤ))) (curriedTensor C) (.up ℤ))
          (ρ_ K).inv (ρ_ L).inv (rightUnitor_inv_comm φ)).f n =
        (ρ_ K).inv.f (n + 1) ≫ (mappingCone.inl
          (mapBifunctorMap φ (𝟙 (𝟙_ (CochainComplex C ℤ))) (curriedTensor C) (.up ℤ))).v
            (n + 1) n (by omega) := by
      simp [mappingCone.map]
    rw [reassoc_of% h1, inl_v_mapBifunctorMappingCone₁Iso_inv φ _ (n + 1) n (by omega)]
    change (mappingCone.inl φ).v (n + 1) n _ ≫ (HomologicalComplex.rightUnitor' _).inv n =
      (HomologicalComplex.rightUnitor' K).inv (n + 1) ≫ _
    rw [HomologicalComplex.rightUnitor'_inv, HomologicalComplex.rightUnitor'_inv,
      Category.assoc, Category.assoc]
    erw [mapBifunctorMappingCone₁Iso.ι_ι₁ φ _ _ (n + 1) 0 (n + 1) (add_zero _) n (by omega) n
        (by omega)]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    rfl
  · rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f]
    congr 1
    have h2 : mappingCone.inr φ ≫
        mappingCone.map φ
          (mapBifunctorMap φ (𝟙 (𝟙_ (CochainComplex C ℤ))) (curriedTensor C) (.up ℤ))
          (ρ_ K).inv (ρ_ L).inv (rightUnitor_inv_comm φ) =
        (ρ_ L).inv ≫ mappingCone.inr
          (mapBifunctorMap φ (𝟙 (𝟙_ (CochainComplex C ℤ))) (curriedTensor C) (.up ℤ)) := by
      simp [mappingCone.map]
    rw [reassoc_of% h2]
    simp only [mapBifunctorMappingCone₁Iso_inv, mapBifunctorMappingCone₁Iso.inr_inv]
    exact rightUnitor_inv_naturality (mappingCone.inr φ)

omit [HasDerivedCategory C] [Abelian.HasFunctorialFlatResolution C] in
/-- Naturality of the right unitor of cochain complexes along `φ`, with `φ ⊗ 𝟙` written as
`mapBifunctorMap`. -/
theorem rightUnitor_comm :
    mapBifunctorMap φ (𝟙 (𝟙_ (CochainComplex C ℤ))) (curriedTensor C) (.up ℤ) ≫ (ρ_ L).hom =
      (ρ_ K).hom ≫ φ :=
  rightUnitor_naturality φ

omit [HasDerivedCategory C] [Abelian.HasFunctorialFlatResolution C] in
/-- The right unitor of the mapping cone of `φ` is the forward arrow of the isomorphism
`mapBifunctorMappingCone₁Iso φ 𝟙 : cone(φ) ⊗ 𝟙 ≅ cone(φ ⊗ 𝟙)`, followed by the map of mapping
cones of the right unitors of `K` and `L`. -/
theorem rightUnitor_hom_mappingCone :
    (mapBifunctorMappingCone₁Iso φ (𝟙_ (CochainComplex C ℤ)) (curriedTensor C)).hom ≫
        mappingCone.map (mapBifunctorMap φ (𝟙 (𝟙_ (CochainComplex C ℤ))) (curriedTensor C) (.up ℤ))
          φ (ρ_ K).hom (ρ_ L).hom (rightUnitor_comm φ) =
      (ρ_ (mappingCone φ)).hom := by
  rw [← cancel_epi (ρ_ (mappingCone φ)).inv, Iso.inv_hom_id, rightUnitor_inv_mappingCone,
    Category.assoc, Iso.inv_hom_id_assoc, ← mappingCone.map_comp]
  simp only [Iso.inv_hom_id, mappingCone.map_id]

/-- **The unit law for the third component of `tensorMappingConeTriangleHom`.** In the derived
category, `Q(cone φ) ◁ ε_Q`, followed by the third component of `tensorMappingConeTriangleHom φ 𝟙`
and by `Q` of the map of mapping cones of the right unitors, is the right unitor of
`Q(cone φ)`. -/
theorem tensorMappingConeTriangleHom_unit_hom₃ :
    (Q.obj (mappingCone φ) ◁ Functor.LaxMonoidal.ε Q) ≫
        (tensorMappingConeTriangleHom φ (𝟙_ (CochainComplex C ℤ))).hom₃ ≫
          Q.map (mappingCone.map
            (mapBifunctorMap φ (𝟙 (𝟙_ (CochainComplex C ℤ))) (curriedTensor C) (.up ℤ))
            φ (ρ_ K).hom (ρ_ L).hom (rightUnitor_comm φ)) =
      (ρ_ (Q.obj (mappingCone φ))).hom := by
  have h : (Q.obj (mappingCone φ) ◁ Functor.LaxMonoidal.ε Q) ≫
      (Functor.LaxMonoidal.μ Q (mappingCone φ) (𝟙_ (CochainComplex C ℤ)) ≫
        Q.map (mapBifunctorMappingCone₁Iso φ (𝟙_ (CochainComplex C ℤ)) (curriedTensor C)).hom) ≫
          Q.map (mappingCone.map
            (mapBifunctorMap φ (𝟙 (𝟙_ (CochainComplex C ℤ))) (curriedTensor C) (.up ℤ))
            φ (ρ_ K).hom (ρ_ L).hom (rightUnitor_comm φ)) =
        (ρ_ (Q.obj (mappingCone φ))).hom := by
    rw [Category.assoc, ← Q.map_comp, rightUnitor_hom_mappingCone]
    exact (Functor.LaxMonoidal.right_unitality Q _).symm
  rw [tensorMappingConeTriangleHom_hom₃]
  exact h

end Langlands.DerivedTensorCone
