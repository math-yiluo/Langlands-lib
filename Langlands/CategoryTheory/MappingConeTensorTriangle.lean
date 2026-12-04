import Langlands.MathlibBase
import Langlands.CategoryTheory.TriangleAdjunction
import WeilConjectures.CategoryTheory.DerivedCategory.SixFunctors.NativeDerivedClosedTensorShifts
import WeilConjectures.FromJoel.Algebra.Homology.BifunctorTriangulated

/-!
# Tensoring mapping cone triangles with a complex in the derived category
-/

noncomputable section

universe w v u

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace Langlands.DerivedTensorCone

open DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C]

local instance hasColimitsOfSize_mappingConeTensorTriangle : HasColimitsOfSize.{0, 0} C :=
  hasColimitsOfSizeShrink C

section ChainLevel

open CochainComplex HomologicalComplex


theorem mapBifunctorMap_comp_id {K L M : CochainComplex C ℤ} (f : K ⟶ L) (g : L ⟶ M)
    (P : CochainComplex C ℤ) :
    mapBifunctorMap (f ≫ g) (𝟙 P) (curriedTensor C) (.up ℤ) =
      mapBifunctorMap f (𝟙 P) (curriedTensor C) (.up ℤ) ≫
        mapBifunctorMap g (𝟙 P) (curriedTensor C) (.up ℤ) :=
  congrArg (fun α => NatTrans.app α P) ((curriedTensor C).map₂CochainComplex.map_comp f g)

theorem mapBifunctorMap_id_comp {K : CochainComplex C ℤ} {P P' P'' : CochainComplex C ℤ}
    (g : P ⟶ P') (g' : P' ⟶ P'') :
    mapBifunctorMap (𝟙 K) (g ≫ g') (curriedTensor C) (.up ℤ) =
      mapBifunctorMap (𝟙 K) g (curriedTensor C) (.up ℤ) ≫
        mapBifunctorMap (𝟙 K) g' (curriedTensor C) (.up ℤ) :=
  ((curriedTensor C).map₂CochainComplex.obj K).map_comp g g'

theorem mapBifunctorMap_interchange {K L : CochainComplex C ℤ} (f : K ⟶ L)
    {P P' : CochainComplex C ℤ} (g : P ⟶ P') :
    mapBifunctorMap f (𝟙 P) (curriedTensor C) (.up ℤ) ≫
        mapBifunctorMap (𝟙 L) g (curriedTensor C) (.up ℤ) =
      mapBifunctorMap (𝟙 K) g (curriedTensor C) (.up ℤ) ≫
        mapBifunctorMap f (𝟙 P') (curriedTensor C) (.up ℤ) :=
  (((curriedTensor C).map₂CochainComplex.map f).naturality g).symm

section Arrow

variable {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂)
  (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (P : CochainComplex C ℤ)

include comm in
theorem mapBifunctorMap_comm :
    mapBifunctorMap φ₁ (𝟙 P) (curriedTensor C) (.up ℤ) ≫
        mapBifunctorMap b (𝟙 P) (curriedTensor C) (.up ℤ) =
      mapBifunctorMap a (𝟙 P) (curriedTensor C) (.up ℤ) ≫
        mapBifunctorMap φ₂ (𝟙 P) (curriedTensor C) (.up ℤ) := by
  rw [← mapBifunctorMap_comp_id, ← mapBifunctorMap_comp_id, comm]

theorem inl_v_mapBifunctorMappingCone₁Iso_inv (n m : ℤ) (h : n + (-1) = m) :
    (mappingCone.inl (mapBifunctorMap φ₁ (𝟙 P) (curriedTensor C) (.up ℤ))).v n m h ≫
        (mapBifunctorMappingCone₁Iso φ₁ P (curriedTensor C)).inv.f m =
      (mapBifunctorMappingCone₁Iso.ι₁ φ₁ P (curriedTensor C)).v n m h := by
  simp [mapBifunctorMappingCone₁Iso.inv]

theorem mapBifunctorMappingCone₁Iso_inv_naturality :
    mappingCone.map _ _ (mapBifunctorMap a (𝟙 P) (curriedTensor C) (.up ℤ))
        (mapBifunctorMap b (𝟙 P) (curriedTensor C) (.up ℤ))
        (mapBifunctorMap_comm φ₁ φ₂ a b comm P) ≫
      (mapBifunctorMappingCone₁Iso φ₂ P (curriedTensor C)).inv =
    (mapBifunctorMappingCone₁Iso φ₁ P (curriedTensor C)).inv ≫
      mapBifunctorMap (mappingCone.map φ₁ φ₂ a b comm) (𝟙 P) (curriedTensor C) (.up ℤ) := by
  have hA : ∀ p, a.f p ≫ (mappingCone.inl φ₂).v p (p - 1) (by omega) =
      (mappingCone.inl φ₁).v p (p - 1) (by omega) ≫
        (mappingCone.map φ₁ φ₂ a b comm).f (p - 1) := by
    intro p
    simp [mappingCone.map]
  ext n
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      reassoc_of% (inl_v_mapBifunctorMappingCone₁Iso_inv φ₁ P (n + 1) n (by omega))]
    have h1 : (mappingCone.inl (mapBifunctorMap φ₁ (𝟙 P) (curriedTensor C) (.up ℤ))).v
          (n + 1) n (by omega) ≫
        (mappingCone.map _ _ (mapBifunctorMap a (𝟙 P) (curriedTensor C) (.up ℤ))
          (mapBifunctorMap b (𝟙 P) (curriedTensor C) (.up ℤ))
          (mapBifunctorMap_comm φ₁ φ₂ a b comm P)).f n =
        (mapBifunctorMap a (𝟙 P) (curriedTensor C) (.up ℤ)).f (n + 1) ≫
          (mappingCone.inl (mapBifunctorMap φ₂ (𝟙 P) (curriedTensor C) (.up ℤ))).v
            (n + 1) n (by omega) := by
      simp [mappingCone.map]
    rw [reassoc_of% h1, inl_v_mapBifunctorMappingCone₁Iso_inv φ₂ P (n + 1) n (by omega)]
    ext p q hpq
    dsimp at hpq
    simp [mapBifunctorMappingCone₁Iso.ι_ι₁ _ _ _ p q (n + 1) hpq n (by omega) (p - 1) (by omega),
      mapBifunctorMappingCone₁Iso.ι_ι₁_assoc _ _ _ p q (n + 1) hpq n (by omega) (p - 1) (by omega)]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hA p, MonoidalCategory.comp_whiskerRight_assoc]
  · rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f]
    have h2 : mappingCone.inr (mapBifunctorMap φ₁ (𝟙 P) (curriedTensor C) (.up ℤ)) ≫
        mappingCone.map _ _ (mapBifunctorMap a (𝟙 P) (curriedTensor C) (.up ℤ))
          (mapBifunctorMap b (𝟙 P) (curriedTensor C) (.up ℤ))
          (mapBifunctorMap_comm φ₁ φ₂ a b comm P) =
        mapBifunctorMap b (𝟙 P) (curriedTensor C) (.up ℤ) ≫
          mappingCone.inr (mapBifunctorMap φ₂ (𝟙 P) (curriedTensor C) (.up ℤ)) := by
      simp [mappingCone.map]
    have h3 : mappingCone.inr φ₁ ≫ mappingCone.map φ₁ φ₂ a b comm = b ≫ mappingCone.inr φ₂ := by
      simp [mappingCone.map]
    congr 1
    rw [reassoc_of% h2]
    simp only [mapBifunctorMappingCone₁Iso_inv, mapBifunctorMappingCone₁Iso.inr_inv,
      mapBifunctorMappingCone₁Iso.inr_inv_assoc, ← mapBifunctorMap_comp_id, h3]

end Arrow

section Right

variable {K L : CochainComplex C ℤ} (φ : K ⟶ L) {P P' : CochainComplex C ℤ} (g : P ⟶ P')

theorem mapBifunctorMappingCone₁Iso_inv_naturality_right :
    mappingCone.map _ _ (mapBifunctorMap (𝟙 K) g (curriedTensor C) (.up ℤ))
        (mapBifunctorMap (𝟙 L) g (curriedTensor C) (.up ℤ))
        (mapBifunctorMap_interchange φ g) ≫
      (mapBifunctorMappingCone₁Iso φ P' (curriedTensor C)).inv =
    (mapBifunctorMappingCone₁Iso φ P (curriedTensor C)).inv ≫
      mapBifunctorMap (𝟙 (mappingCone φ)) g (curriedTensor C) (.up ℤ) := by
  ext n
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      reassoc_of% (inl_v_mapBifunctorMappingCone₁Iso_inv φ P (n + 1) n (by omega))]
    have h1 : (mappingCone.inl (mapBifunctorMap φ (𝟙 P) (curriedTensor C) (.up ℤ))).v
          (n + 1) n (by omega) ≫
        (mappingCone.map _ _ (mapBifunctorMap (𝟙 K) g (curriedTensor C) (.up ℤ))
          (mapBifunctorMap (𝟙 L) g (curriedTensor C) (.up ℤ))
          (mapBifunctorMap_interchange φ g)).f n =
        (mapBifunctorMap (𝟙 K) g (curriedTensor C) (.up ℤ)).f (n + 1) ≫
          (mappingCone.inl (mapBifunctorMap φ (𝟙 P') (curriedTensor C) (.up ℤ))).v
            (n + 1) n (by omega) := by
      simp [mappingCone.map]
    rw [reassoc_of% h1, inl_v_mapBifunctorMappingCone₁Iso_inv φ P' (n + 1) n (by omega)]
    ext p q hpq
    dsimp at hpq
    simp [mapBifunctorMappingCone₁Iso.ι_ι₁ _ _ _ p q (n + 1) hpq n (by omega) (p - 1) (by omega),
      mapBifunctorMappingCone₁Iso.ι_ι₁_assoc _ _ _ p q (n + 1) hpq n (by omega) (p - 1) (by omega)]
    rw [whisker_exchange_assoc]
  · rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f]
    have h2 : mappingCone.inr (mapBifunctorMap φ (𝟙 P) (curriedTensor C) (.up ℤ)) ≫
        mappingCone.map _ _ (mapBifunctorMap (𝟙 K) g (curriedTensor C) (.up ℤ))
          (mapBifunctorMap (𝟙 L) g (curriedTensor C) (.up ℤ))
          (mapBifunctorMap_interchange φ g) =
        mapBifunctorMap (𝟙 L) g (curriedTensor C) (.up ℤ) ≫
          mappingCone.inr (mapBifunctorMap φ (𝟙 P') (curriedTensor C) (.up ℤ)) := by
      simp [mappingCone.map]
    congr 1
    rw [reassoc_of% h2]
    simp only [mapBifunctorMappingCone₁Iso_inv, mapBifunctorMappingCone₁Iso.inr_inv,
      mapBifunctorMappingCone₁Iso.inr_inv_assoc]
    exact (mapBifunctorMap_interchange (mappingCone.inr φ) g).symm

end Right


section HomForms

variable {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂)
  (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (P : CochainComplex C ℤ)

theorem mapBifunctorMappingCone₁Iso_hom_naturality :
    (mapBifunctorMappingCone₁Iso φ₁ P (curriedTensor C)).hom ≫
      mappingCone.map _ _ (mapBifunctorMap a (𝟙 P) (curriedTensor C) (.up ℤ))
        (mapBifunctorMap b (𝟙 P) (curriedTensor C) (.up ℤ))
        (mapBifunctorMap_comm φ₁ φ₂ a b comm P) =
    mapBifunctorMap (mappingCone.map φ₁ φ₂ a b comm) (𝟙 P) (curriedTensor C) (.up ℤ) ≫
      (mapBifunctorMappingCone₁Iso φ₂ P (curriedTensor C)).hom := by
  rw [← Iso.comp_inv_eq, Category.assoc, mapBifunctorMappingCone₁Iso_inv_naturality,
    Iso.hom_inv_id_assoc]

theorem mapBifunctorMappingCone₁Iso_hom_naturality_right {K L : CochainComplex C ℤ}
    (φ : K ⟶ L) {P P' : CochainComplex C ℤ} (g : P ⟶ P') :
    (mapBifunctorMappingCone₁Iso φ P (curriedTensor C)).hom ≫
      mappingCone.map _ _ (mapBifunctorMap (𝟙 K) g (curriedTensor C) (.up ℤ))
        (mapBifunctorMap (𝟙 L) g (curriedTensor C) (.up ℤ))
        (mapBifunctorMap_interchange φ g) =
    mapBifunctorMap (𝟙 (mappingCone φ)) g (curriedTensor C) (.up ℤ) ≫
      (mapBifunctorMappingCone₁Iso φ P' (curriedTensor C)).hom := by
  rw [← Iso.comp_inv_eq, Category.assoc, mapBifunctorMappingCone₁Iso_inv_naturality_right,
    Iso.hom_inv_id_assoc]

end HomForms

section

variable {K L : CochainComplex C ℤ} (f : K ⟶ L) (P : CochainComplex C ℤ)

theorem map₂MappingConeTriangleIso_hom_hom₁ :
    (CochainComplex.map₂CochainComplexFlipObjMapMappingConeTriangleIso
      (curriedTensor C) f P).hom.hom₁ = 𝟙 _ := rfl

theorem map₂MappingConeTriangleIso_hom_hom₂ :
    (CochainComplex.map₂CochainComplexFlipObjMapMappingConeTriangleIso
      (curriedTensor C) f P).hom.hom₂ = 𝟙 _ := rfl

theorem map₂MappingConeTriangleIso_hom_hom₃ :
    (CochainComplex.map₂CochainComplexFlipObjMapMappingConeTriangleIso
      (curriedTensor C) f P).hom.hom₃ =
      (CochainComplex.mapBifunctorMappingCone₁Iso f P (curriedTensor C)).hom := rfl

end

end ChainLevel

variable [HasDerivedCategory.{w} C] [MonoidalClosed C] [BraidedCategory C]
  [Abelian.HasFunctorialFlatResolution C]

/-- The tensorator `Q(L) ⊗ Q(P) ⟶ Q(L ⊗ P)` of the localization functor `Q`, as a natural
transformation in the first variable `L`. -/
def tensorRightQ (P : CochainComplex C ℤ) :
    Q ⋙ (curriedTensor (DerivedCategory C)).flip.obj (Q.obj P) ⟶
      (curriedTensor C).map₂CochainComplex.flip.obj P ⋙ Q :=
  (Functor.LaxMonoidal.μNatTrans (Q (C := C))).flipApp P

theorem tensorRightQ_app (P L : CochainComplex C ℤ) :
    (tensorRightQ P).app L = Functor.LaxMonoidal.μ Q L P := rfl

instance commShift_tensorRightQ (P : CochainComplex C ℤ) :
    NatTrans.CommShift (tensorRightQ P) ℤ where
  shift_comm a := by
    ext L
    have h := (nativeDerivedClosedTensorShifts C).2.1 L P a
    have ht : (((curriedTensor C).map₂CochainComplex.flip.obj P).commShiftIso a).hom.app L =
        (CochainComplex.mapBifunctorShift₁Iso L P (curriedTensor C) a).hom :=
      Functor.commShiftIso_map₂CochainComplex_flip_hom_app (curriedTensor C) L P a
    have h1 : (Functor.uncurry.obj (curriedTensor (DerivedCategory C))).map
        (CategoryTheory.Prod.mkHom ((Q.commShiftIso a).hom.app L) (𝟙 (Q.obj P))) =
        (Q.commShiftIso a).hom.app L ▷ Q.obj P := by
      simp only [Functor.uncurry_obj_map, curriedTensor_map_app, curriedTensor_obj_map,
        CategoryTheory.Prod.mkHom, MonoidalCategory.whiskerLeft_id]
      erw [Category.comp_id]
    rw [h1] at h
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app, tensorRightQ_app, ht, Functor.flip_obj_map,
      curriedTensor_map_app, Category.assoc]
    exact h.symm

/-- For a K-flat complex `P` the tensorator `Q(L) ⊗ Q(P) ⟶ Q(L ⊗ P)` is invertible. -/
theorem isIso_μ_of_kFlat_right (L P : CochainComplex C ℤ)
    (hP : (HomologicalComplex.quasiIso C (.up ℤ)).kFlat P) :
    IsIso (Functor.LaxMonoidal.μ (Q (C := C)) L P) := by
  have : IsIso (Functor.LaxMonoidal.μ (Qh (C := C))
      ((HomotopyCategory.quotient C (.up ℤ)).obj L)
      ((HomotopyCategory.quotient C (.up ℤ)).obj P)) :=
    DerivedMonoidal.isIso_counit_app_app_of_kFlat_right Qh _ _ _
      ((HomotopyCategory.kFlat_quotient_obj_iff _).2 hP)
  change IsIso (((quotientCompQhIso C).inv.app L ⊗ₘ (quotientCompQhIso C).inv.app P) ≫
    (Functor.LaxMonoidal.μ (Qh (C := C)) _ _ ≫
      Qh.map (Functor.LaxMonoidal.μ (HomotopyCategory.quotient C (.up ℤ)) L P)) ≫
    (quotientCompQhIso C).hom.app _)
  infer_instance

instance isIso_tensorRightQ (P : CochainComplex C ℤ)
    [hP : Fact ((HomologicalComplex.quasiIso C (.up ℤ)).kFlat P)] :
    IsIso (tensorRightQ P) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro L
  exact isIso_μ_of_kFlat_right L P hP.out

/-- The comparison from the tensor product with `Q(P)` of the image of the mapping cone triangle
of `f` to the image of the mapping cone triangle of `f ⊗ 𝟙 P`: the tensorator of `Q` on the three
vertices, followed by `Q` of the isomorphism `cone(f) ⊗ P ≅ cone(f ▷ P)`. -/
def tensorMappingConeTriangleHom {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (P : CochainComplex C ℤ) :
    ((curriedTensor (DerivedCategory C)).flip.obj (Q.obj P)).mapTriangle.obj
        (Q.mapTriangle.obj (CochainComplex.mappingCone.triangle f)) ⟶
      Q.mapTriangle.obj (CochainComplex.mappingCone.triangle
        (HomologicalComplex.mapBifunctorMap f (𝟙 P) (curriedTensor C) (.up ℤ))) :=
  (Functor.mapTriangleCompIso Q _).inv.app _ ≫
    (DerivedCone.mapTriangleNatTrans (tensorRightQ P)).app _ ≫
    (Functor.mapTriangleCompIso _ Q).hom.app _ ≫
    Q.mapTriangle.map (CochainComplex.map₂CochainComplexFlipObjMapMappingConeTriangleIso
      (curriedTensor C) f P).hom


theorem tensorMappingConeTriangleHom_hom₁ {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (P : CochainComplex C ℤ) :
    (tensorMappingConeTriangleHom f P).hom₁ = Functor.LaxMonoidal.μ Q K P := by
  rw [tensorMappingConeTriangleHom, comp_hom₁, comp_hom₁, comp_hom₁, Functor.mapTriangle_map_hom₁]
  refine (Category.id_comp _).trans ?_
  refine (congrArg (fun (g : Q.obj (K ⊗ P) ⟶ Q.obj (K ⊗ P)) =>
    Functor.LaxMonoidal.μ Q K P ≫ g) ?_).trans (Category.comp_id _)
  exact (Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _)

theorem tensorMappingConeTriangleHom_hom₂ {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (P : CochainComplex C ℤ) :
    (tensorMappingConeTriangleHom f P).hom₂ = Functor.LaxMonoidal.μ Q L P := by
  rw [tensorMappingConeTriangleHom, comp_hom₂, comp_hom₂, comp_hom₂, Functor.mapTriangle_map_hom₂]
  refine (Category.id_comp _).trans ?_
  refine (congrArg (fun (g : Q.obj (L ⊗ P) ⟶ Q.obj (L ⊗ P)) =>
    Functor.LaxMonoidal.μ Q L P ≫ g) ?_).trans (Category.comp_id _)
  exact (Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _)

theorem tensorMappingConeTriangleHom_hom₃ {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (P : CochainComplex C ℤ) :
    (tensorMappingConeTriangleHom f P).hom₃ =
      Functor.LaxMonoidal.μ Q (CochainComplex.mappingCone f) P ≫
        Q.map (CochainComplex.mapBifunctorMappingCone₁Iso f P (curriedTensor C)).hom := by
  rw [tensorMappingConeTriangleHom, comp_hom₃, comp_hom₃, comp_hom₃, Functor.mapTriangle_map_hom₃,
    map₂MappingConeTriangleIso_hom_hom₃]
  refine (Category.id_comp _).trans ?_
  exact congrArg (fun g => Functor.LaxMonoidal.μ Q (CochainComplex.mappingCone f) P ≫ g)
    (Category.id_comp _)

theorem isIso_tensorMappingConeTriangleHom {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (P : CochainComplex C ℤ) (hP : (HomologicalComplex.quasiIso C (.up ℤ)).kFlat P) :
    IsIso (tensorMappingConeTriangleHom f P) := by
  refine Triangle.isIso_of_isIsos _ ?_ ?_ ?_
  · rw [tensorMappingConeTriangleHom_hom₁]; exact isIso_μ_of_kFlat_right K P hP
  · rw [tensorMappingConeTriangleHom_hom₂]; exact isIso_μ_of_kFlat_right L P hP
  · rw [tensorMappingConeTriangleHom_hom₃]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      (isIso_μ_of_kFlat_right (CochainComplex.mappingCone f) P hP)
      (Iso.isIso_hom (Q.mapIso (CochainComplex.mapBifunctorMappingCone₁Iso f P (curriedTensor C))))

section Naturality

open CochainComplex HomologicalComplex

variable {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂)
  (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (P : CochainComplex C ℤ)

/-- The comparison `tensorMappingConeTriangleHom` is natural in the morphism of complexes: it
commutes with the morphisms of mapping cone triangles induced by a commutative square. -/
theorem tensorMappingConeTriangleHom_naturality :
    ((curriedTensor (DerivedCategory C)).flip.obj (Q.obj P)).mapTriangle.map
        (Q.mapTriangle.map (mappingCone.triangleMap φ₁ φ₂ a b comm)) ≫
      tensorMappingConeTriangleHom φ₂ P =
    tensorMappingConeTriangleHom φ₁ P ≫
      Q.mapTriangle.map (mappingCone.triangleMap _ _
        (mapBifunctorMap a (𝟙 P) (curriedTensor C) (.up ℤ))
        (mapBifunctorMap b (𝟙 P) (curriedTensor C) (.up ℤ))
        (mapBifunctorMap_comm φ₁ φ₂ a b comm P)) := by
  refine Triangle.hom_ext _ _ ?_ ?_ ?_
  · rw [comp_hom₁, comp_hom₁, tensorMappingConeTriangleHom_hom₁,
      tensorMappingConeTriangleHom_hom₁]
    exact Functor.LaxMonoidal.μ_natural_left Q a P
  · rw [comp_hom₂, comp_hom₂, tensorMappingConeTriangleHom_hom₂,
      tensorMappingConeTriangleHom_hom₂]
    exact Functor.LaxMonoidal.μ_natural_left Q b P
  · rw [comp_hom₃, comp_hom₃, tensorMappingConeTriangleHom_hom₃,
      tensorMappingConeTriangleHom_hom₃]
    have h := Functor.LaxMonoidal.μ_natural_left Q (mappingCone.map φ₁ φ₂ a b comm) P
    have h' := congrArg Q.map (mapBifunctorMappingCone₁Iso_hom_naturality φ₁ φ₂ a b comm P)
    rw [Q.map_comp, Q.map_comp] at h'
    exact ((reassoc_of% h) _).trans ((congrArg
      (Functor.LaxMonoidal.μ Q (mappingCone φ₁) P ≫ ·) h'.symm).trans (Category.assoc _ _ _).symm)

/-- The comparison `tensorMappingConeTriangleHom` is natural in the complex `P`. -/
theorem tensorMappingConeTriangleHom_naturality_right {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    {P P' : CochainComplex C ℤ} (g : P ⟶ P') :
    (DerivedCone.mapTriangleNatTrans ((curriedTensor (DerivedCategory C)).flip.map
        (Q.map g))).app (Q.mapTriangle.obj (mappingCone.triangle φ)) ≫
      tensorMappingConeTriangleHom φ P' =
    tensorMappingConeTriangleHom φ P ≫
      Q.mapTriangle.map (mappingCone.triangleMap _ _
        (mapBifunctorMap (𝟙 K) g (curriedTensor C) (.up ℤ))
        (mapBifunctorMap (𝟙 L) g (curriedTensor C) (.up ℤ))
        (mapBifunctorMap_interchange φ g)) := by
  refine Triangle.hom_ext _ _ ?_ ?_ ?_
  · rw [comp_hom₁, comp_hom₁, tensorMappingConeTriangleHom_hom₁,
      tensorMappingConeTriangleHom_hom₁]
    exact Functor.LaxMonoidal.μ_natural_right Q K g
  · rw [comp_hom₂, comp_hom₂, tensorMappingConeTriangleHom_hom₂,
      tensorMappingConeTriangleHom_hom₂]
    exact Functor.LaxMonoidal.μ_natural_right Q L g
  · rw [comp_hom₃, comp_hom₃, tensorMappingConeTriangleHom_hom₃,
      tensorMappingConeTriangleHom_hom₃]
    have h := Functor.LaxMonoidal.μ_natural_right Q (mappingCone φ) g
    have h' := congrArg Q.map (mapBifunctorMappingCone₁Iso_hom_naturality_right φ g)
    rw [Q.map_comp, Q.map_comp] at h'
    exact ((reassoc_of% h) _).trans ((congrArg
      (Functor.LaxMonoidal.μ Q (mappingCone φ) P ≫ ·) h'.symm).trans (Category.assoc _ _ _).symm)

end Naturality

end Langlands.DerivedTensorCone
