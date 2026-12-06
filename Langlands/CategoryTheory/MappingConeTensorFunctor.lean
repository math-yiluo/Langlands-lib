import Langlands.CategoryTheory.DerivedConeTensorExchange
import Langlands.Tactic.KernelCongr

/-!
# Tensorators of functors on complexes and mapping cones

For an additive lax monoidal functor `s` whose tensorator on cochain complexes is given on each
summand by its tensorator on objects, the tensorator of `s` on complexes is compatible with the
identification of the tensor product of a mapping cone with a complex with a mapping cone
(`mapBifunctorMappingCone₁Iso_hom_μ`). From this, `mappingConeTriangleExchange_app_tensor_hom₃`
proves the chain-level compatibility of the exchange of mapping cone triangles with the tensor
comparisons of chain tensor data, and `mapHomologicalComplex_μ_comp_app_tensor` reduces the
monoidality of a transformation of functors on complexes to its monoidality on objects.
-/

noncomputable section

universe v u v' u' v₂ u₂ v₃ u₃

open CategoryTheory Limits MonoidalCategory

namespace Langlands.DerivedTensorCone

open CochainComplex HomologicalComplex

section Cone

variable {D : Type u'} [Category.{v'} D] [Abelian D] [IsGrothendieckAbelian.{v'} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  {D' : Type u₃} [Category.{v₃} D'] [Abelian D'] [IsGrothendieckAbelian.{v₃} D']
  [MonoidalCategory D'] [MonoidalPreadditive D'] [MonoidalClosed D'] [BraidedCategory D']

local instance hasColimitsOfSize_mappingConeTensorFunctor_D : HasColimitsOfSize.{0, 0} D :=
  hasColimitsOfSizeShrink D

local instance hasColimitsOfSize_mappingConeTensorFunctor_D' : HasColimitsOfSize.{0, 0} D' :=
  hasColimitsOfSizeShrink D'

variable (s : D ⥤ D') [s.Additive] [s.LaxMonoidal]
  [(s.mapHomologicalComplex (.up ℤ)).LaxMonoidal]

omit [IsGrothendieckAbelian.{v'} D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalClosed D] [BraidedCategory D] in
/-- The map of mapping cones induced by a commutative square is compatible with the left
inclusions `inl` in each degree. -/
theorem mappingCone_inl_v_map_f {K₁ L₁ K₂ L₂ : CochainComplex D ℤ} (φ₁ : K₁ ⟶ L₁)
    (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (n m : ℤ)
    (h : n + (-1) = m) :
    (mappingCone.inl φ₁).v n m h ≫ (mappingCone.map φ₁ φ₂ a b comm).f m =
      a.f n ≫ (mappingCone.inl φ₂).v n m h := by
  simp [mappingCone.map]

omit [IsGrothendieckAbelian.{v'} D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalClosed D] [BraidedCategory D] in
/-- The map of mapping cones induced by a commutative square is compatible with the right
inclusions `inr`. -/
theorem mappingCone_inr_map {K₁ L₁ K₂ L₂ : CochainComplex D ℤ} (φ₁ : K₁ ⟶ L₁)
    (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    mappingCone.inr φ₁ ≫ mappingCone.map φ₁ φ₂ a b comm = b ≫ mappingCone.inr φ₂ := by
  simp [mappingCone.map]

omit [MonoidalClosed D] [BraidedCategory D] in
/-- The first inclusion `ι₁` into the tensor product of a mapping cone with a complex, followed by
the isomorphism `mapBifunctorMappingCone₁Iso` with the mapping cone of the tensored morphism, is
the left inclusion of that mapping cone. -/
theorem ι₁_v_mapBifunctorMappingCone₁Iso_hom {K₁ L₁ : CochainComplex D ℤ} (φ : K₁ ⟶ L₁)
    (K₂ : CochainComplex D ℤ) (n m : ℤ) (h : n + (-1) = m) :
    (mapBifunctorMappingCone₁Iso.ι₁ φ K₂ (curriedTensor D)).v n m h ≫
        (mapBifunctorMappingCone₁Iso φ K₂ (curriedTensor D)).hom.f m =
      (mappingCone.inl (mapBifunctorMap φ (𝟙 K₂) (curriedTensor D) (.up ℤ))).v n m h := by
  rw [← inl_v_mapBifunctorMappingCone₁Iso_inv φ K₂ n m h, Category.assoc,
    ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id]

/-- `mapBifunctorMap f (𝟙 K)` for the tensor product is the right whiskering `f ▷ K`, so that it
combines with a following right whiskering. -/
theorem mapBifunctorMap_id_comp_whiskerRight {A B E : CochainComplex D' ℤ} (f : A ⟶ B)
    (g : B ⟶ E) (K : CochainComplex D' ℤ) {W : CochainComplex D' ℤ} (h : E ⊗ K ⟶ W) :
    mapBifunctorMap f (𝟙 K) (curriedTensor D') (.up ℤ) ≫ g ▷ K ≫ h = (f ≫ g) ▷ K ≫ h := by
  rw [comp_whiskerRight, Category.assoc]
  rfl

/-- The right inclusion of a mapping cone, tensored with a complex and followed by
`mapBifunctorMappingCone₁Iso`, is the right inclusion of the mapping cone of the tensored
morphism. -/
theorem inr_whiskerRight_mapBifunctorMappingCone₁Iso_hom {K₁ L₁ : CochainComplex D ℤ}
    (φ : K₁ ⟶ L₁) (K₂ : CochainComplex D ℤ) :
    mappingCone.inr φ ▷ K₂ ≫ (mapBifunctorMappingCone₁Iso φ K₂ (curriedTensor D)).hom =
      mappingCone.inr _ := by
  kexact mapBifunctorMap_inr_mapBifunctorMappingCone₁Iso_hom φ K₂ (curriedTensor D)

variable (hμ : ∀ (K L : CochainComplex D ℤ) (p q n : ℤ) (h : p + q = n),
    ιTensorObj ((s.mapHomologicalComplex (.up ℤ)).obj K) ((s.mapHomologicalComplex (.up ℤ)).obj L)
        p q n h ≫ (Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ)) K L).f n =
      Functor.LaxMonoidal.μ s (K.X p) (L.X q) ≫ s.map (ιTensorObj K L p q n h))

/-- A morphism into a summand `A.X p ⊗ K.X q` of a tensor product of complexes, followed by the
inclusion of the summand and by `f ▷ K` in degree `n`, is the composite morphism into
`B.X p ⊗ K.X q` followed by the inclusion of that summand. -/
theorem curriedTensor_map_app_ι_whiskerRight_f {A B K : CochainComplex D' ℤ} {X : D'}
    (p q n : ℤ) (g : X ⟶ A.X p) (f : A ⟶ B)
    (h : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (p, q) = n) {W : D'} (r : (B ⊗ K).X n ⟶ W) :
    ((curriedTensor D').map g).app (K.X q) ≫ ιMapBifunctor A K (curriedTensor D') (.up ℤ) p q n h ≫
        (f ▷ K).f n ≫ r =
      ((g ≫ f.f p) ▷ K.X q) ≫ ιMapBifunctor B K (curriedTensor D') (.up ℤ) p q n h ≫ r := by
  rw [curriedTensor_map_app, comp_whiskerRight, Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact (ι_mapBifunctorMap f (𝟙 K) (curriedTensor D') (.up ℤ) p q n h).trans (by simp)

omit [MonoidalClosed D] [BraidedCategory D] in
/-- On the summand `K₁^{p+1} ⊗ K₂^q`, the left inclusion of the mapping cone of `φ : K₁ ⟶ L₁`
whiskered by `K₂` and followed by the inclusion of the summand is the inclusion of the summand of
`K₁ ⊗ K₂` followed by the first inclusion `ι₁` of `mapBifunctorMappingCone₁Iso`. -/
@[reassoc]
theorem inl_v_whiskerRight_ιTensorObj {K₁ L₁ : CochainComplex D ℤ} (φ : K₁ ⟶ L₁)
    (K₂ : CochainComplex D ℤ) (p q n : ℤ) (h : p + q = n) :
    (mappingCone.inl φ).v (p + 1) p (by omega) ▷ K₂.X q ≫
        ιTensorObj (mappingCone φ) K₂ p q n h =
      ιTensorObj K₁ K₂ (p + 1) q (n + 1) (by omega) ≫
        (mapBifunctorMappingCone₁Iso.ι₁ φ K₂ (curriedTensor D)).v (n + 1) n (by omega) :=
  (mapBifunctorMappingCone₁Iso.ι_ι₁ φ K₂ (curriedTensor D) (p + 1) q (n + 1) (by omega) n
    (by omega) p rfl).symm

omit [IsGrothendieckAbelian.{v'} D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalClosed D] [BraidedCategory D] [IsGrothendieckAbelian.{v₃} D'] [MonoidalCategory D']
  [MonoidalPreadditive D'] [MonoidalClosed D'] [BraidedCategory D'] [s.LaxMonoidal]
  [(s.mapHomologicalComplex (.up ℤ)).LaxMonoidal] in
/-- The image under `s` of the left inclusion of a mapping cone, followed by the comparison
`mappingCone.mapHomologicalComplexIso`, is the left inclusion of the mapping cone of the image
morphism. -/
theorem map_inl_v_mapHomologicalComplexIso_hom {A B : CochainComplex D ℤ} (ψ : A ⟶ B) (n : ℤ) :
    s.map ((mappingCone.inl ψ).v (n + 1) n (by omega)) ≫
        (mappingCone.mapHomologicalComplexIso ψ s).hom.f n =
      (mappingCone.inl ((s.mapHomologicalComplex (.up ℤ)).map ψ)).v (n + 1) n (by omega) := by
  rw [← Langlands.DerivedCone.inl_v_mapHomologicalComplexIso_inv ψ s n, Category.assoc,
    ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id]

set_option maxHeartbeats 1000000 in
include hμ in
/-- The tensorator of `s` on complexes is compatible with the isomorphisms
`mapBifunctorMappingCone₁Iso` identifying the tensor product of a mapping cone with a complex with
the mapping cone of the tensored morphism, and with the comparisons
`mappingCone.mapHomologicalComplexIso` of `s` with mapping cones, provided the tensorator of `s` on
complexes is given on each summand by its tensorator on objects (`hμ`). -/
theorem mapBifunctorMappingCone₁Iso_hom_μ {K₁ L₁ : CochainComplex D ℤ} (φ : K₁ ⟶ L₁)
    (K₂ : CochainComplex D ℤ) :
    Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ)) (mappingCone φ) K₂ ≫
        (s.mapHomologicalComplex (.up ℤ)).map
          (mapBifunctorMappingCone₁Iso φ K₂ (curriedTensor D)).hom ≫
        (mappingCone.mapHomologicalComplexIso
          (mapBifunctorMap φ (𝟙 K₂) (curriedTensor D) (.up ℤ)) s).hom =
      ((mappingCone.mapHomologicalComplexIso φ s).hom ▷
          (s.mapHomologicalComplex (.up ℤ)).obj K₂) ≫
        (mapBifunctorMappingCone₁Iso ((s.mapHomologicalComplex (.up ℤ)).map φ)
          ((s.mapHomologicalComplex (.up ℤ)).obj K₂) (curriedTensor D')).hom ≫
        mappingCone.map _ _ (Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ)) K₁ K₂)
          (Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ)) L₁ K₂)
          (Functor.LaxMonoidal.μ_natural_left _ φ K₂) := by
  rw [← cancel_epi ((mapBifunctorMappingCone₁Iso ((s.mapHomologicalComplex (.up ℤ)).map φ)
      ((s.mapHomologicalComplex (.up ℤ)).obj K₂) (curriedTensor D')).inv ≫
    ((mappingCone.mapHomologicalComplexIso φ s).inv ▷ (s.mapHomologicalComplex (.up ℤ)).obj K₂))]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc]
  have hinr : mappingCone.inr _ ≫
      (mapBifunctorMappingCone₁Iso ((s.mapHomologicalComplex (.up ℤ)).map φ)
        ((s.mapHomologicalComplex (.up ℤ)).obj K₂) (curriedTensor D')).inv ≫
      ((mappingCone.mapHomologicalComplexIso φ s).inv ▷
        (s.mapHomologicalComplex (.up ℤ)).obj K₂) ≫
      Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ)) (mappingCone φ) K₂ ≫
      (s.mapHomologicalComplex (.up ℤ)).map
        (mapBifunctorMappingCone₁Iso φ K₂ (curriedTensor D)).hom ≫
      (mappingCone.mapHomologicalComplexIso
        (mapBifunctorMap φ (𝟙 K₂) (curriedTensor D) (.up ℤ)) s).hom =
      Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ)) L₁ K₂ ≫ mappingCone.inr _ := by
    have h₁ : mappingCone.inr ((s.mapHomologicalComplex (.up ℤ)).map φ) ≫
        (mappingCone.mapHomologicalComplexIso φ s).inv =
          (s.mapHomologicalComplex (.up ℤ)).map (mappingCone.inr φ) := by
      rw [Iso.comp_inv_eq, mappingCone.map_inr]
    rw [mapBifunctorMappingCone₁Iso_inv, mapBifunctorMappingCone₁Iso.inr_inv_assoc,
      mapBifunctorMap_id_comp_whiskerRight]
    rw [h₁, Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.map_comp_assoc]
    rw [inr_whiskerRight_mapBifunctorMappingCone₁Iso_hom, mappingCone.map_inr]
  ext n
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · rw [mappingCone_inl_v_map_f]
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
    rw [← Category.assoc, inl_v_mapBifunctorMappingCone₁Iso_inv]
    refine HomologicalComplex.mapBifunctor.hom_ext
      (K₁ := (s.mapHomologicalComplex (.up ℤ)).obj K₁) (K₂ := (s.mapHomologicalComplex (.up ℤ)).obj K₂)
      (F := curriedTensor D') (c := .up ℤ) (fun p q hpq => ?_)
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [mapBifunctorMappingCone₁Iso.ι_ι₁_assoc _ _ _ (p' + 1) q (n + 1) hpq n (by omega) p' rfl,
      curriedTensor_map_app_ι_whiskerRight_f,
      Langlands.DerivedCone.inl_v_mapHomologicalComplexIso_inv φ s p',
      reassoc_of% (hμ (mappingCone φ) K₂ p' q n _)]
    erw [Functor.LaxMonoidal.μ_natural_left_assoc]
    rw [← s.map_comp_assoc, ← s.map_comp_assoc]
    simp only [Category.assoc]
    rw [inl_v_whiskerRight_ιTensorObj_assoc φ K₂ p' q n (by have := hpq; dsimp at this; omega),
      ι₁_v_mapBifunctorMappingCone₁Iso_hom, s.map_comp_assoc,
      map_inl_v_mapHomologicalComplexIso_hom, reassoc_of% (hμ K₁ K₂ (p' + 1) q (n + 1) hpq)]
    rfl
  · rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, hinr, mappingCone_inr_map]
    rfl

include hμ in
/-- `mapBifunctorMappingCone₁Iso_hom_μ` with the target mapping cone written as the mapping cone
of the image of `mapBifunctorMap φ (𝟙 K₂)`. -/
@[reassoc]
theorem mapBifunctorMappingCone₁Iso_hom_μ' {K₁ L₁ : CochainComplex D ℤ} (φ : K₁ ⟶ L₁)
    (K₂ : CochainComplex D ℤ) :
    Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ)) (mappingCone φ) K₂ ≫
        (s.mapHomologicalComplex (.up ℤ)).map
          (mapBifunctorMappingCone₁Iso φ K₂ (curriedTensor D)).hom ≫
        (mappingCone.mapHomologicalComplexIso
          (mapBifunctorMap φ (𝟙 K₂) (curriedTensor D) (.up ℤ)) s).hom =
      ((mappingCone.mapHomologicalComplexIso φ s).hom ▷
          (s.mapHomologicalComplex (.up ℤ)).obj K₂) ≫
        (mapBifunctorMappingCone₁Iso ((s.mapHomologicalComplex (.up ℤ)).map φ)
          ((s.mapHomologicalComplex (.up ℤ)).obj K₂) (curriedTensor D')).hom ≫
        mappingCone.map
          (mapBifunctorMap ((s.mapHomologicalComplex (.up ℤ)).map φ)
            (𝟙 ((s.mapHomologicalComplex (.up ℤ)).obj K₂)) (curriedTensor D') (.up ℤ))
          ((s.mapHomologicalComplex (.up ℤ)).map
            (mapBifunctorMap φ (𝟙 K₂) (curriedTensor D) (.up ℤ)))
          (Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ)) K₁ K₂)
          (Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ)) L₁ K₂)
          (by kexact Functor.LaxMonoidal.μ_natural_left (s.mapHomologicalComplex (.up ℤ)) φ K₂) := by
  kexact mapBifunctorMappingCone₁Iso_hom_μ s hμ φ K₂

omit [IsGrothendieckAbelian.{v₃} D'] [MonoidalCategory D'] [MonoidalPreadditive D']
  [MonoidalClosed D'] [BraidedCategory D'] in
/-- `mappingCone.map` only depends on the two morphisms of the square. -/
theorem mappingCone_map_congr {K₁ L₁ K₂ L₂ : CochainComplex D' ℤ} {φ₁ : K₁ ⟶ L₁}
    {φ₂ : K₂ ⟶ L₂} {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (ha : a = a') (hb : b = b')
    (comm : φ₁ ≫ b = a ≫ φ₂) :
    mappingCone.map φ₁ φ₂ a b comm = mappingCone.map φ₁ φ₂ a' b' (ha ▸ hb ▸ comm) :=
  Langlands.DerivedCone.mappingCone_map_congr φ₁ φ₂ ha hb comm

/-- On the summand `K₁.X p ⊗ K₂.X q`, the tensor product of two morphisms of complexes is the
tensor product of their components. -/
@[reassoc]
theorem ιTensorObj_tensorHom_f {K₁ K₂ L₁ L₂ : CochainComplex D' ℤ} (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂)
    (p q n : ℤ) (h : p + q = n) :
    ιTensorObj K₁ K₂ p q n h ≫ (f ⊗ₘ g).f n = (f.f p ⊗ₘ g.f q) ≫ ιTensorObj L₁ L₂ p q n h := by
  refine (ι_mapBifunctorMap f g (curriedTensor D') (.up ℤ) p q n h).trans ?_
  simp [MonoidalCategory.tensorHom_def]

omit [IsGrothendieckAbelian.{v₃} D'] [MonoidalCategory D'] [MonoidalPreadditive D']
  [MonoidalClosed D'] [BraidedCategory D'] in
/-- Two composites of three maps of mapping cones agree when the composites of their first
components and of their second components agree. -/
theorem comp_mappingCone_map_comp₃_eq
    {K₁ L₁ K₂ L₂ K₃ L₃ K₄ L₄ K₂' L₂' K₃' L₃' : CochainComplex D' ℤ}
    {φ₁ : K₁ ⟶ L₁} {φ₂ : K₂ ⟶ L₂} {φ₃ : K₃ ⟶ L₃} {φ₄ : K₄ ⟶ L₄} {φ₂' : K₂' ⟶ L₂'}
    {φ₃' : K₃' ⟶ L₃'}
    {a₁ : K₁ ⟶ K₂} {b₁ : L₁ ⟶ L₂} {a₂ : K₂ ⟶ K₃} {b₂ : L₂ ⟶ L₃} {a₃ : K₃ ⟶ K₄} {b₃ : L₃ ⟶ L₄}
    {a₁' : K₁ ⟶ K₂'} {b₁' : L₁ ⟶ L₂'} {a₂' : K₂' ⟶ K₃'} {b₂' : L₂' ⟶ L₃'} {a₃' : K₃' ⟶ K₄}
    {b₃' : L₃' ⟶ L₄}
    {c₁ : φ₁ ≫ b₁ = a₁ ≫ φ₂} {c₂ : φ₂ ≫ b₂ = a₂ ≫ φ₃} {c₃ : φ₃ ≫ b₃ = a₃ ≫ φ₄}
    {c₁' : φ₁ ≫ b₁' = a₁' ≫ φ₂'} {c₂' : φ₂' ≫ b₂' = a₂' ≫ φ₃'} {c₃' : φ₃' ≫ b₃' = a₃' ≫ φ₄}
    (ha : a₁ ≫ a₂ ≫ a₃ = a₁' ≫ a₂' ≫ a₃') (hb : b₁ ≫ b₂ ≫ b₃ = b₁' ≫ b₂' ≫ b₃')
    {W W' : CochainComplex D' ℤ} (x : W ⟶ W') (y : W' ⟶ mappingCone φ₁) :
    x ≫ y ≫ mappingCone.map φ₁ φ₂ a₁ b₁ c₁ ≫ mappingCone.map φ₂ φ₃ a₂ b₂ c₂ ≫
        mappingCone.map φ₃ φ₄ a₃ b₃ c₃ =
      x ≫ y ≫ mappingCone.map φ₁ φ₂' a₁' b₁' c₁' ≫ mappingCone.map φ₂' φ₃' a₂' b₂' c₂' ≫
        mappingCone.map φ₃' φ₄ a₃' b₃' c₃' := by
  rw [← mappingCone.map_comp, ← mappingCone.map_comp, ← mappingCone.map_comp,
    ← mappingCone.map_comp]
  congr 2
  exact mappingCone_map_congr ha hb _

/-- Naturality of `mapBifunctorMappingCone₁Iso` in both variables, for a morphism of mapping
cones tensored with a morphism of complexes. -/
theorem map_tensorHom_mapBifunctorMappingCone₁Iso_hom {K₁ L₁ K₂ L₂ : CochainComplex D' ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)
    {P P' : CochainComplex D' ℤ} (g : P ⟶ P') {W : CochainComplex D' ℤ}
    (h : mappingCone (mapBifunctorMap φ₂ (𝟙 P') (curriedTensor D') (.up ℤ)) ⟶ W) :
    (mappingCone.map φ₁ φ₂ a b comm ⊗ₘ g) ≫
        (mapBifunctorMappingCone₁Iso φ₂ P' (curriedTensor D')).hom ≫ h =
      (mapBifunctorMappingCone₁Iso φ₁ P (curriedTensor D')).hom ≫
        mappingCone.map (mapBifunctorMap φ₁ (𝟙 P) (curriedTensor D') (.up ℤ))
          (mapBifunctorMap φ₂ (𝟙 P') (curriedTensor D') (.up ℤ)) (a ⊗ₘ g) (b ⊗ₘ g)
          (by
            change φ₁ ▷ P ≫ (b ⊗ₘ g) = (a ⊗ₘ g) ≫ φ₂ ▷ P'
            rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight, comm]) ≫ h := by
  have hl := mapBifunctorMappingCone₁Iso_hom_naturality φ₁ φ₂ a b comm P
  have hr := mapBifunctorMappingCone₁Iso_hom_naturality_right φ₂ g
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  erw [← reassoc_of% hr, ← reassoc_of% hl, ← mappingCone.map_comp_assoc]
  exact congrArg (_ ≫ · ≫ h)
    (mappingCone_map_congr (MonoidalCategory.tensorHom_def a g).symm
      (MonoidalCategory.tensorHom_def b g).symm _)

end Cone

section Exchange

open DerivedCone

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [IsGrothendieckAbelian.{v'} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  {C' : Type u₂} [Category.{v₂} C'] [Abelian C'] [IsGrothendieckAbelian.{v₂} C']
  [MonoidalCategory C'] [MonoidalPreadditive C'] [MonoidalClosed C'] [BraidedCategory C']
  {D' : Type u₃} [Category.{v₃} D'] [Abelian D'] [IsGrothendieckAbelian.{v₃} D']
  [MonoidalCategory D'] [MonoidalPreadditive D'] [MonoidalClosed D'] [BraidedCategory D']

local instance hasColimitsOfSize_mappingConeTensorFunctor_C₁ : HasColimitsOfSize.{0, 0} C :=
  hasColimitsOfSizeShrink C

local instance hasColimitsOfSize_mappingConeTensorFunctor_D₁ : HasColimitsOfSize.{0, 0} D :=
  hasColimitsOfSizeShrink D

local instance hasColimitsOfSize_mappingConeTensorFunctor_C'₁ : HasColimitsOfSize.{0, 0} C' :=
  hasColimitsOfSizeShrink C'

local instance hasColimitsOfSize_mappingConeTensorFunctor_D'₁ : HasColimitsOfSize.{0, 0} D' :=
  hasColimitsOfSizeShrink D'

variable {F G : C ⥤ D} [F.Additive] [G.Additive] {τ : F ⟶ G} (tt : ChainTensorData τ)
  {F' G' : C' ⥤ D'} [F'.Additive] [G'.Additive] {τ' : F' ⟶ G'} (tt' : ChainTensorData τ')
  (t : C ⥤ C') [t.Additive] (s : D ⥤ D') [s.Additive]
  (a : F ⋙ s ⟶ t ⋙ F') (b : G ⋙ s ⟶ t ⋙ G')
  (comm : Functor.whiskerRight τ s ≫ b = a ≫ Functor.whiskerLeft t τ')

omit [IsGrothendieckAbelian.{v} C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C]
  [BraidedCategory C] [IsGrothendieckAbelian.{v'} D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalClosed D] [BraidedCategory D] [IsGrothendieckAbelian.{v₂} C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalClosed C'] [BraidedCategory C']
  [IsGrothendieckAbelian.{v₃} D'] [MonoidalCategory D'] [MonoidalPreadditive D']
  [MonoidalClosed D'] [BraidedCategory D'] in
/-- The third component of the exchange of mapping cone triangles. -/
theorem mappingConeTriangleExchange_app_hom₃ (K : CochainComplex C ℤ) :
    ((mappingConeTriangleExchange τ τ' t s a b comm).app K).hom₃ =
      (mappingCone.mapHomologicalComplexIso
          ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) s).hom ≫
        mappingCone.map _ _ ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K)
          ((NatTrans.mapHomologicalComplex b (.up ℤ)).app K) (exchange_comm τ τ' t s a b comm K) :=
  rfl

variable [s.LaxMonoidal] [(s.mapHomologicalComplex (.up ℤ)).LaxMonoidal]
  [(t.mapHomologicalComplex (.up ℤ)).LaxMonoidal]

set_option maxHeartbeats 1000000 in
/-- The exchange of mapping cone triangles is compatible with the comparisons of mapping cones
with tensor products, provided the comparisons `a` and `b` are compatible with the comparisons
`tt` and `tt'` and the tensorators of `s` and `t`. -/
theorem mappingConeTriangleExchange_app_tensor_hom₃
    (hμ : ∀ (K L : CochainComplex D ℤ) (p q n : ℤ) (h : p + q = n),
      ιTensorObj ((s.mapHomologicalComplex (.up ℤ)).obj K) ((s.mapHomologicalComplex (.up ℤ)).obj L)
          p q n h ≫ (Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ)) K L).f n =
        Functor.LaxMonoidal.μ s (K.X p) (L.X q) ≫ s.map (ιTensorObj K L p q n h))
    (hA : ∀ K P : CochainComplex C ℤ,
      Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ))
          ((F.mapHomologicalComplex (.up ℤ)).obj K) ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        (s.mapHomologicalComplex (.up ℤ)).map (tt.a K P) ≫
        (NatTrans.mapHomologicalComplex a (.up ℤ)).app (K ⊗ P) =
      ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K ⊗ₘ
          (NatTrans.mapHomologicalComplex a (.up ℤ)).app P) ≫
        tt'.a ((t.mapHomologicalComplex (.up ℤ)).obj K) ((t.mapHomologicalComplex (.up ℤ)).obj P) ≫
        (F'.mapHomologicalComplex (.up ℤ)).map
          (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) K P))
    (hB : ∀ K P : CochainComplex C ℤ,
      Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ))
          ((G.mapHomologicalComplex (.up ℤ)).obj K) ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        (s.mapHomologicalComplex (.up ℤ)).map (tt.b K P) ≫
        (NatTrans.mapHomologicalComplex b (.up ℤ)).app (K ⊗ P) =
      ((NatTrans.mapHomologicalComplex b (.up ℤ)).app K ⊗ₘ
          (NatTrans.mapHomologicalComplex a (.up ℤ)).app P) ≫
        tt'.b ((t.mapHomologicalComplex (.up ℤ)).obj K) ((t.mapHomologicalComplex (.up ℤ)).obj P) ≫
        (G'.mapHomologicalComplex (.up ℤ)).map
          (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) K P))
    (K P : CochainComplex C ℤ) :
    Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ))
        (CochainComplex.mappingCone ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K))
        ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
      (s.mapHomologicalComplex (.up ℤ)).map
        ((CochainComplex.mapBifunctorMappingCone₁Iso
            ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K)
            ((F.mapHomologicalComplex (.up ℤ)).obj P) (curriedTensor D)).hom ≫
          CochainComplex.mappingCone.map _ _ (tt.a K P) (tt.b K P) (tt.comm K P)) ≫
      ((mappingConeTriangleExchange τ τ' t s a b comm).app (K ⊗ P)).hom₃ =
    (((mappingConeTriangleExchange τ τ' t s a b comm).app K).hom₃ ⊗ₘ
        (NatTrans.mapHomologicalComplex a (.up ℤ)).app P) ≫
      (CochainComplex.mapBifunctorMappingCone₁Iso
          ((NatTrans.mapHomologicalComplex τ' (.up ℤ)).app
            ((t.mapHomologicalComplex (.up ℤ)).obj K))
          ((F'.mapHomologicalComplex (.up ℤ)).obj ((t.mapHomologicalComplex (.up ℤ)).obj P))
          (curriedTensor D')).hom ≫
      CochainComplex.mappingCone.map _ _
        (tt'.a ((t.mapHomologicalComplex (.up ℤ)).obj K) ((t.mapHomologicalComplex (.up ℤ)).obj P))
        (tt'.b ((t.mapHomologicalComplex (.up ℤ)).obj K) ((t.mapHomologicalComplex (.up ℤ)).obj P))
        (tt'.comm ((t.mapHomologicalComplex (.up ℤ)).obj K)
          ((t.mapHomologicalComplex (.up ℤ)).obj P)) ≫
      CochainComplex.mappingCone.map _ _
        ((F'.mapHomologicalComplex (.up ℤ)).map
          (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) K P))
        ((G'.mapHomologicalComplex (.up ℤ)).map
          (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) K P))
        ((NatTrans.mapHomologicalComplex τ' (.up ℤ)).naturality _).symm := by
  have H :
      Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ))
          (mappingCone ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K))
          ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        (s.mapHomologicalComplex (.up ℤ)).map
          ((mapBifunctorMappingCone₁Iso
              ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K)
              ((F.mapHomologicalComplex (.up ℤ)).obj P) (curriedTensor D)).hom ≫
            mappingCone.map
              (mapBifunctorMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K)
                (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj P)) (curriedTensor D) (.up ℤ))
              ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (K ⊗ P))
              (tt.a K P) (tt.b K P) (by kexact tt.comm K P)) ≫
        (mappingCone.mapHomologicalComplexIso
            ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (K ⊗ P)) s).hom ≫
        mappingCone.map _ _ ((NatTrans.mapHomologicalComplex a (.up ℤ)).app (K ⊗ P))
          ((NatTrans.mapHomologicalComplex b (.up ℤ)).app (K ⊗ P))
          (exchange_comm τ τ' t s a b comm (K ⊗ P)) =
      (@MonoidalCategoryStruct.tensorHom (CochainComplex D' ℤ) _ _ _ _
          ((s.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj P))
          ((F'.mapHomologicalComplex (.up ℤ)).obj ((t.mapHomologicalComplex (.up ℤ)).obj P))
          ((mappingCone.mapHomologicalComplexIso
              ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K) s).hom ≫
            mappingCone.map _ _ ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K)
              ((NatTrans.mapHomologicalComplex b (.up ℤ)).app K)
              (exchange_comm τ τ' t s a b comm K))
          ((NatTrans.mapHomologicalComplex a (.up ℤ)).app P)) ≫
        (mapBifunctorMappingCone₁Iso
            ((NatTrans.mapHomologicalComplex τ' (.up ℤ)).app
              ((t.mapHomologicalComplex (.up ℤ)).obj K))
            ((F'.mapHomologicalComplex (.up ℤ)).obj ((t.mapHomologicalComplex (.up ℤ)).obj P))
            (curriedTensor D')).hom ≫
        mappingCone.map
          (mapBifunctorMap ((NatTrans.mapHomologicalComplex τ' (.up ℤ)).app
              ((t.mapHomologicalComplex (.up ℤ)).obj K))
            (𝟙 ((F'.mapHomologicalComplex (.up ℤ)).obj ((t.mapHomologicalComplex (.up ℤ)).obj P)))
            (curriedTensor D') (.up ℤ))
          ((NatTrans.mapHomologicalComplex τ' (.up ℤ)).app
            ((t.mapHomologicalComplex (.up ℤ)).obj K ⊗ (t.mapHomologicalComplex (.up ℤ)).obj P))
          (tt'.a ((t.mapHomologicalComplex (.up ℤ)).obj K) ((t.mapHomologicalComplex (.up ℤ)).obj P))
          (tt'.b ((t.mapHomologicalComplex (.up ℤ)).obj K) ((t.mapHomologicalComplex (.up ℤ)).obj P))
          (by kexact tt'.comm ((t.mapHomologicalComplex (.up ℤ)).obj K)
                ((t.mapHomologicalComplex (.up ℤ)).obj P)) ≫
        mappingCone.map _ _
          ((F'.mapHomologicalComplex (.up ℤ)).map
            (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) K P))
          ((G'.mapHomologicalComplex (.up ℤ)).map
            (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) K P))
          ((NatTrans.mapHomologicalComplex τ' (.up ℤ)).naturality _).symm := by
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% (Langlands.DerivedCone.mapHomologicalComplexIso_hom_naturality s _ _ _ _ _),
      mapBifunctorMappingCone₁Iso_hom_μ'_assoc s hμ,
      ← MonoidalCategory.whiskerRight_comp_tensorHom]
    simp only [Category.assoc]
    rw [map_tensorHom_mapBifunctorMappingCone₁Iso_hom
      (φ₁ := (s.mapHomologicalComplex (.up ℤ)).map ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app K))
      (φ₂ := (NatTrans.mapHomologicalComplex τ' (.up ℤ)).app ((t.mapHomologicalComplex (.up ℤ)).obj K))
      (a := (NatTrans.mapHomologicalComplex a (.up ℤ)).app K)
      (b := (NatTrans.mapHomologicalComplex b (.up ℤ)).app K)
      (comm := exchange_comm τ τ' t s a b comm K)
      (P := (s.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj P))
      (P' := (F'.mapHomologicalComplex (.up ℤ)).obj ((t.mapHomologicalComplex (.up ℤ)).obj P))
      (g := (NatTrans.mapHomologicalComplex a (.up ℤ)).app P)]
    exact comp_mappingCone_map_comp₃_eq (hA K P) (hB K P) _ _
  refine Eq.trans ?_ (H.trans ?_)
  · rfl
  · rfl

/-- The chain-level form of the monoidality of `a : F ⋙ s ⟶ t ⋙ F'`: if the tensorators of
`F`, `F'`, `s` and `t` on complexes are given on each summand by their tensorators on objects,
and `a` is compatible with the tensorators of the composites on objects, then so is the induced
transformation of functors on complexes. -/
theorem mapHomologicalComplex_μ_comp_app_tensor [F.LaxMonoidal] [F'.LaxMonoidal] [t.LaxMonoidal]
    [(F.mapHomologicalComplex (.up ℤ)).LaxMonoidal]
    [(F'.mapHomologicalComplex (.up ℤ)).LaxMonoidal]
    (hs : ∀ (K L : CochainComplex D ℤ) (p q n : ℤ) (h : p + q = n),
      ιTensorObj ((s.mapHomologicalComplex (.up ℤ)).obj K) ((s.mapHomologicalComplex (.up ℤ)).obj L)
          p q n h ≫ (Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ)) K L).f n =
        Functor.LaxMonoidal.μ s (K.X p) (L.X q) ≫ s.map (ιTensorObj K L p q n h))
    (hF : ∀ (K L : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n),
      ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj K) ((F.mapHomologicalComplex (.up ℤ)).obj L)
          p q n h ≫ (Functor.LaxMonoidal.μ (F.mapHomologicalComplex (.up ℤ)) K L).f n =
        Functor.LaxMonoidal.μ F (K.X p) (L.X q) ≫ F.map (ιTensorObj K L p q n h))
    (hF' : ∀ (K L : CochainComplex C' ℤ) (p q n : ℤ) (h : p + q = n),
      ιTensorObj ((F'.mapHomologicalComplex (.up ℤ)).obj K)
          ((F'.mapHomologicalComplex (.up ℤ)).obj L) p q n h ≫
          (Functor.LaxMonoidal.μ (F'.mapHomologicalComplex (.up ℤ)) K L).f n =
        Functor.LaxMonoidal.μ F' (K.X p) (L.X q) ≫ F'.map (ιTensorObj K L p q n h))
    (ht : ∀ (K L : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n),
      ιTensorObj ((t.mapHomologicalComplex (.up ℤ)).obj K) ((t.mapHomologicalComplex (.up ℤ)).obj L)
          p q n h ≫ (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) K L).f n =
        Functor.LaxMonoidal.μ t (K.X p) (L.X q) ≫ t.map (ιTensorObj K L p q n h))
    (ha : ∀ X Y : C,
      Functor.LaxMonoidal.μ s (F.obj X) (F.obj Y) ≫ s.map (Functor.LaxMonoidal.μ F X Y) ≫
          a.app (X ⊗ Y) =
        (a.app X ⊗ₘ a.app Y) ≫ Functor.LaxMonoidal.μ F' (t.obj X) (t.obj Y) ≫
          F'.map (Functor.LaxMonoidal.μ t X Y))
    (K P : CochainComplex C ℤ) :
    Functor.LaxMonoidal.μ (s.mapHomologicalComplex (.up ℤ))
        ((F.mapHomologicalComplex (.up ℤ)).obj K) ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
      (s.mapHomologicalComplex (.up ℤ)).map
        (Functor.LaxMonoidal.μ (F.mapHomologicalComplex (.up ℤ)) K P) ≫
      (NatTrans.mapHomologicalComplex a (.up ℤ)).app (K ⊗ P) =
    ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K ⊗ₘ
        (NatTrans.mapHomologicalComplex a (.up ℤ)).app P) ≫
      Functor.LaxMonoidal.μ (F'.mapHomologicalComplex (.up ℤ))
        ((t.mapHomologicalComplex (.up ℤ)).obj K) ((t.mapHomologicalComplex (.up ℤ)).obj P) ≫
      (F'.mapHomologicalComplex (.up ℤ)).map
        (Functor.LaxMonoidal.μ (t.mapHomologicalComplex (.up ℤ)) K P) := by
  ext n
  refine HomologicalComplex.mapBifunctor.hom_ext
    (K₁ := (s.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj K))
    (K₂ := (s.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj P))
    (F := curriedTensor D') (c := .up ℤ) (fun p q hpq => ?_)
  have hpq' : p + q = n := hpq
  have hnat := a.naturality (ιTensorObj K P p q n hpq')
  simp only [Functor.comp_map] at hnat
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    NatTrans.mapHomologicalComplex_app_f]
  rw [reassoc_of% (hs _ _ p q n hpq'), ← s.map_comp_assoc, hF K P p q n hpq', s.map_comp_assoc]
  erw [hnat, reassoc_of% (ha (K.X p) (P.X q)), ιTensorObj_tensorHom_f_assoc]
  erw [reassoc_of% (hF' ((t.mapHomologicalComplex (.up ℤ)).obj K)
    ((t.mapHomologicalComplex (.up ℤ)).obj P) p q n hpq')]
  rw [← F'.map_comp, ← F'.map_comp]
  erw [ht K P p q n hpq']
  rfl

end Exchange

end Langlands.DerivedTensorCone
