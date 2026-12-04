import Langlands.Cohomology.ExactBaseChange.ResolutionProof
import Langlands.Cohomology.ExactBaseChange.Paste

/-!
# Functoriality of pullback maps on right derived functors along exact functors

Let `F₁ : C₁ ⥤ D` and `F₂ : C₂ ⥤ D` be additive functors, where `C₁` and `C₂` are abelian
with injective resolutions, and let `α : C₁ ⥤ C₂` be an exact additive functor. A natural
transformation `τ : F₁ ⟶ α ⋙ F₂` induces in every degree `n` the pullback transformation

`exactPullbackNatTrans τ n : F₁.rightDerived n ⟶ α ⋙ F₂.rightDerived n`,

the right derived transformation of `τ` followed by the comparison
`compComparisonNatTrans α F₂ n` of `ExactBaseChange`. This file computes it on arbitrary right
resolutions and proves its functoriality:

* `resolutionComparison_exactPullbackNatTrans`: after the comparison map of a right resolution
  `ε` of `A`, the component at `A` is the homology map of a cochain map built from `τ`, followed
  by the comparison map of a right resolution of `α A`.
* `exactPullbackNatTrans_id`: for the identity functor and the identity transformation, the
  pullback is the identity.
* `exactPullbackNatTrans_comp`: for `τ₁ : F₁ ⟶ α ⋙ F₂` and `τ₂ : F₂ ⟶ β ⋙ F₃`, the pullback of
  the composite `τ₁ ≫ α ◁ τ₂` along `α ⋙ β` is the pullback of `τ₁` followed by `α` applied
  to the pullback of `τ₂`.
* `exactPullbackNatTrans_comp_whiskerRight`: composing `τ` with a natural transformation
  `θ : α ⟶ α'` of exact functors composes the pullback with `θ` on derived functors.
-/

noncomputable section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Cohomology.ExactBaseChange

open AcyclicResolution

/-- A composite of additive functors between abelian categories that preserve homology
preserves homology. -/
theorem preservesHomology_comp {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃]
    (α : C₁ ⥤ C₂) [α.Additive] [α.PreservesHomology] (β : C₂ ⥤ C₃) [β.Additive]
    [β.PreservesHomology] : (α ⋙ β).PreservesHomology := by
  have := α.preservesFiniteLimits_of_preservesHomology
  have := α.preservesFiniteColimits_of_preservesHomology
  have := β.preservesFiniteLimits_of_preservesHomology
  have := β.preservesFiniteColimits_of_preservesHomology
  infer_instance

section RightDerived

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u₄} [Category.{v₄} D] [Abelian D]

/-- The comparison map of a right resolution `ε` for `G`, followed by the component of
`NatTrans.rightDerived σ n`, is the homology map of `σ` on the resolution followed by the
comparison map of `ε` for `G'`. -/
@[reassoc]
theorem resolutionComparison_rightDerived_app {G G' : C ⥤ D} [G.Additive] [G'.Additive]
    (σ : G ⟶ G') {A : C} {K : CochainComplex C ℕ}
    (ε : (CochainComplex.single₀ C).obj A ⟶ K) [QuasiIso ε] (n : ℕ) :
    resolutionComparison G ε n ≫ (NatTrans.rightDerived σ n).app A =
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
          ((NatTrans.mapHomologicalComplex σ (ComplexShape.up ℕ)).app K) ≫
        resolutionComparison G' ε n := by
  rw [InjectiveResolution.rightDerived_app_eq σ (injectiveResolution A) n]
  simp only [resolutionComparison, comparison, Category.assoc, Iso.inv_hom_id_assoc,
    Functor.comp_map]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    NatTrans.mapHomologicalComplex_naturality]

/-- For the chosen injective resolution `I` of `A`, the comparison map of `I.ι` is the inverse
of Mathlib's identification of `Rⁿ G A` with the homology of `G I`. -/
theorem resolutionComparison_injectiveResolution (G : C ⥤ D) [G.Additive] (A : C) (n : ℕ) :
    resolutionComparison G (injectiveResolution A).ι n =
      ((injectiveResolution A).isoRightDerivedObj G n).inv := by
  rw [resolutionComparison_eq G _ (injectiveResolution A) (𝟙 _) (Category.comp_id _) n]
  simp only [comparison, CategoryTheory.Functor.map_id, Category.id_comp]

end RightDerived

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasInjectiveResolutions C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasInjectiveResolutions C₂]
  {D : Type u₄} [Category.{v₄} D] [Abelian D]
  {F₁ : C₁ ⥤ D} [F₁.Additive] {F₂ : C₂ ⥤ D} [F₂.Additive]

section Pullback

variable {α : C₁ ⥤ C₂} [α.Additive] [PreservesFiniteLimits α] [α.PreservesHomology]

/-- The pullback transformation `Rⁿ F₁ ⟶ α ⋙ Rⁿ F₂` induced by `τ : F₁ ⟶ α ⋙ F₂` along the
exact functor `α`: the right derived transformation of `τ`, followed by
`compComparisonNatTrans α F₂ n`. -/
def exactPullbackNatTrans (τ : F₁ ⟶ α ⋙ F₂) (n : ℕ) :
    F₁.rightDerived n ⟶ α ⋙ F₂.rightDerived n :=
  NatTrans.rightDerived τ n ≫ compComparisonNatTrans α F₂ n

omit [HasInjectiveResolutions C₁] [HasInjectiveResolutions C₂] [PreservesFiniteLimits α]
  [α.PreservesHomology] in
/-- The cochain map `F₁ K ⟶ F₂ K'` given by `τ` on `K`, the identification of `(α ⋙ F₂) K` with
`F₂ (α K)`, and `F₂ ψ`. -/
def pullbackComplexMap (τ : F₁ ⟶ α ⋙ F₂) {K : CochainComplex C₁ ℕ} {K' : CochainComplex C₂ ℕ}
    (ψ : (α.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶ K') :
    (F₁.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶
      (F₂.mapHomologicalComplex (ComplexShape.up ℕ)).obj K' :=
  (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℕ)).app K ≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (α ⋙ F₂)) (ComplexShape.up ℕ)).inv.app K ≫
      (F₂.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ

omit [HasInjectiveResolutions C₁] [HasInjectiveResolutions C₂] [PreservesFiniteLimits α]
  [α.PreservesHomology] in
@[simp]
lemma pullbackComplexMap_f (τ : F₁ ⟶ α ⋙ F₂) {K : CochainComplex C₁ ℕ}
    {K' : CochainComplex C₂ ℕ} (ψ : (α.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶ K')
    (q : ℕ) : (pullbackComplexMap τ ψ).f q = τ.app (K.X q) ≫ F₂.map (ψ.f q) := by
  simp [pullbackComplexMap]

/-- The pullback computed with right resolutions: for a right resolution `ε` of `A`, a right
resolution `ε'` of `α A` and a cochain map `ψ : α K ⟶ K'` compatible with the augmentations, the
comparison map of `ε` followed by the component of `exactPullbackNatTrans τ n` at `A` is the
homology map of `pullbackComplexMap τ ψ` followed by the comparison map of `ε'`. -/
@[reassoc]
theorem resolutionComparison_exactPullbackNatTrans (τ : F₁ ⟶ α ⋙ F₂) {A : C₁}
    {K : CochainComplex C₁ ℕ} {K' : CochainComplex C₂ ℕ}
    (ε : (CochainComplex.single₀ C₁).obj A ⟶ K) [QuasiIso ε]
    (ε' : (CochainComplex.single₀ C₂).obj (α.obj A) ⟶ K') [QuasiIso ε']
    (ψ : (α.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶ K')
    (hψ : mapResolutionAugmentation α ε ≫ ψ = ε') (n : ℕ) :
    resolutionComparison F₁ ε n ≫ (exactPullbackNatTrans τ n).app A =
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
          (pullbackComplexMap τ ψ) ≫
        resolutionComparison F₂ ε' n := by
  have := quasiIso_mapResolutionAugmentation α ε
  have he := resolutionComparison_compComparison F₂ (Iso.refl (α ⋙ F₂)) ε
    (fun q => Langlands.AlgebraicGeometry.Modules.DerivedSections.isZero_rightDerived_succ_of_preservesHomology
      α A q) n
  rw [exactPullbackNatTrans, NatTrans.comp_app, compComparisonNatTrans_app,
    resolutionComparison_rightDerived_app_assoc τ ε n, he,
    resolutionComparison_mapResolutionAugmentation hψ n, pullbackComplexMap,
    Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]

end Pullback

section Identity

variable [(𝟭 C₁).PreservesHomology]

/-- The pullback of the identity transformation along the identity functor is the identity. -/
theorem exactPullbackNatTrans_id (n : ℕ) :
    exactPullbackNatTrans (α := 𝟭 C₁) (Functor.leftUnitor F₁).inv n =
      (Functor.leftUnitor (F₁.rightDerived n)).inv := by
  ext A
  let I := injectiveResolution A
  have := isIso_resolutionComparison_injectiveResolution (F₁ := F₁) A n
  apply (cancel_epi (resolutionComparison F₁ (injectiveResolution A).ι n)).1
  have hψ : mapResolutionAugmentation (𝟭 C₁) I.ι ≫
      (Functor.mapHomologicalComplexIdIso C₁ (ComplexShape.up ℕ)).hom.app I.cocomplex = I.ι := by
    ext
    simp only [HomologicalComplex.comp_f, mapResolutionAugmentation_f_zero, Functor.id_map,
      Functor.mapHomologicalComplexIdIso_hom_app_f]
    exact Category.comp_id _
  rw [resolutionComparison_exactPullbackNatTrans _ I.ι I.ι _ hψ n]
  have hΦ : pullbackComplexMap (α := 𝟭 C₁) (Functor.leftUnitor F₁).inv
      ((Functor.mapHomologicalComplexIdIso C₁ (ComplexShape.up ℕ)).hom.app I.cocomplex) =
        𝟙 _ := by
    ext q
    simp
  rw [hΦ, CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Functor.leftUnitor_inv_app, Category.comp_id]
  rfl

end Identity

section Composition

variable {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasInjectiveResolutions C₃]
  {F₃ : C₃ ⥤ D} [F₃.Additive]
  {α : C₁ ⥤ C₂} [α.Additive] [PreservesFiniteLimits α] [α.PreservesHomology]
  {β : C₂ ⥤ C₃} [β.Additive] [PreservesFiniteLimits β] [β.PreservesHomology]
  [(α ⋙ β).PreservesHomology]

/-- The pullback of `τ₁ ≫ α ◁ τ₂` along `α ⋙ β` is the pullback of `τ₁` along `α` followed by
`α` applied to the pullback of `τ₂` along `β`. -/
theorem exactPullbackNatTrans_comp (τ₁ : F₁ ⟶ α ⋙ F₂) (τ₂ : F₂ ⟶ β ⋙ F₃) (n : ℕ) :
    exactPullbackNatTrans (α := α ⋙ β) (τ₁ ≫ Functor.whiskerLeft α τ₂) n =
      exactPullbackNatTrans τ₁ n ≫ Functor.whiskerLeft α (exactPullbackNatTrans τ₂ n) := by
  ext A
  let I := injectiveResolution A
  have := isIso_resolutionComparison_injectiveResolution (F₁ := F₁) A n
  apply (cancel_epi (resolutionComparison F₁ (injectiveResolution A).ι n)).1
  have := quasiIso_mapResolutionAugmentation α I.ι
  have := quasiIso_mapResolutionAugmentation β (mapResolutionAugmentation α I.ι)
  let ψ := (Functor.mapHomologicalComplexCompIso (Iso.refl (α ⋙ β)) (ComplexShape.up ℕ)).inv.app
    I.cocomplex
  have hψ : mapResolutionAugmentation (α ⋙ β) I.ι ≫ ψ =
      mapResolutionAugmentation β (mapResolutionAugmentation α I.ι) := by
    ext
    simp [ψ]
  rw [NatTrans.comp_app, Functor.whiskerLeft_app,
    resolutionComparison_exactPullbackNatTrans _ I.ι _ ψ hψ n,
    resolutionComparison_exactPullbackNatTrans_assoc τ₁ I.ι (mapResolutionAugmentation α I.ι)
      (𝟙 _) (Category.comp_id _) n,
    resolutionComparison_exactPullbackNatTrans τ₂ (mapResolutionAugmentation α I.ι)
      (mapResolutionAugmentation β (mapResolutionAugmentation α I.ι)) (𝟙 _)
      (Category.comp_id _) n,
    ← Functor.map_comp_assoc]
  congr 2
  ext q
  simp [ψ]

end Composition

section WhiskerRight

variable {α α' : C₁ ⥤ C₂} [α.Additive] [PreservesFiniteLimits α] [α.PreservesHomology]
  [α'.Additive] [PreservesFiniteLimits α'] [α'.PreservesHomology]

/-- Composing `τ` with a natural transformation `θ : α ⟶ α'` of exact functors composes the
pullback with `θ` on the derived functors of `F₂`. -/
theorem exactPullbackNatTrans_comp_whiskerRight (τ : F₁ ⟶ α ⋙ F₂) (θ : α ⟶ α') (n : ℕ) :
    exactPullbackNatTrans (τ ≫ Functor.whiskerRight θ F₂) n =
      exactPullbackNatTrans τ n ≫ Functor.whiskerRight θ (F₂.rightDerived n) := by
  ext A
  let I := injectiveResolution A
  have := isIso_resolutionComparison_injectiveResolution (F₁ := F₁) A n
  apply (cancel_epi (resolutionComparison F₁ (injectiveResolution A).ι n)).1
  have := quasiIso_mapResolutionAugmentation α I.ι
  have := quasiIso_mapResolutionAugmentation α' I.ι
  have hg : mapResolutionAugmentation α I.ι ≫
      (NatTrans.mapHomologicalComplex θ (ComplexShape.up ℕ)).app I.cocomplex =
        (CochainComplex.single₀ C₂).map (θ.app A) ≫ mapResolutionAugmentation α' I.ι := by
    ext
    simp only [HomologicalComplex.comp_f, mapResolutionAugmentation_f_zero,
      NatTrans.mapHomologicalComplex_app_f, CochainComplex.single₀_map_f_zero]
    exact θ.naturality _
  rw [NatTrans.comp_app, Functor.whiskerRight_app,
    resolutionComparison_exactPullbackNatTrans _ I.ι (mapResolutionAugmentation α' I.ι) (𝟙 _)
      (Category.comp_id _) n,
    resolutionComparison_exactPullbackNatTrans_assoc τ I.ι (mapResolutionAugmentation α I.ι)
      (𝟙 _) (Category.comp_id _) n,
    ← resolutionComparison_naturality F₂ (mapResolutionAugmentation α I.ι)
      (mapResolutionAugmentation α' I.ι) (θ.app A) _ hg n,
    Functor.comp_map, ← Functor.map_comp_assoc]
  congr 2
  ext q
  simp

end WhiskerRight

end Langlands.Cohomology.ExactBaseChange
