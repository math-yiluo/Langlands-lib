import Langlands.GroupScheme.ConstantFinite

/-! # Sections of a finite constant group scheme and locally constant functions -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ConstantFinite

variable {S : Scheme.{u}} {G : Type v} {T U Z : Over S}

/-- The open subscheme on which a locally constant function takes a given value. -/
def fibre (d : LocallyConstant T.left G) (i : G) : T.left.Opens :=
  ⟨{x | d x = i}, d.isLocallyConstant.isOpen_fiber i⟩

/-- The open cover of a test scheme by the fibres of a locally constant function. -/
abbrev fibreCover (d : LocallyConstant T.left G) : T.left.OpenCover.{v} :=
  T.left.openCoverOfIsOpenCover (fibre d) (by
    apply eq_top_iff.mpr
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨d x, rfl⟩)

/-- The inclusion of a fibre, as a morphism of tests over the base. -/
def fibreHom (d : LocallyConstant T.left G) (i : G) :
    Over.mk ((fibre d i).ι ≫ T.hom) ⟶ T :=
  Over.homMk (fibre d i).ι rfl

lemma comap_fibreHom (d : LocallyConstant T.left G) (i : G) :
    d.comap (fibreHom d i).left.base.hom = LocallyConstant.const _ i := by
  ext z
  exact z.2

/-- Two morphisms out of a test agree once they agree wherever a given locally constant
function is constant. -/
theorem hom_ext_of_const (d : LocallyConstant T.left G) {x y : T ⟶ Z}
    (h : ∀ {U : Over S} (f : U ⟶ T) (i : G),
      d.comap f.left.base.hom = LocallyConstant.const U.left i → f ≫ x = f ≫ y) :
    x = y := by
  apply Over.OverMorphism.ext
  apply (fibreCover d).hom_ext
  intro i
  exact congrArg (fun g => g.left) (h (fibreHom d i) i (comap_fibreHom d i))

/-- Morphisms prescribed on the fibres of a locally constant function glue. -/
theorem exists_glue (d : LocallyConstant T.left G) (φ : G → (T ⟶ Z)) :
    ∃ y : T ⟶ Z, ∀ {U : Over S} (f : U ⟶ T) (i : G),
      d.comap f.left.base.hom = LocallyConstant.const U.left i → f ≫ y = f ≫ φ i := by
  let C := fibreCover d
  let m (i : G) := C.f i ≫ (φ i).left
  have hm (i j : G) : pullback.fst (C.f i) (C.f j) ≫ m i =
      pullback.snd (C.f i) (C.f j) ≫ m j := by
    by_cases h : i = j
    · subst j
      exact pullback.condition_assoc _
    apply Scheme.hom_ext_of_forall
    intro z
    have hi : d (C.f i (pullback.fst (C.f i) (C.f j) z)) = i :=
      (pullback.fst (C.f i) (C.f j) z).2
    have hj : d (C.f j (pullback.snd (C.f i) (C.f j) z)) = j :=
      (pullback.snd (C.f i) (C.f j) z).2
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply] at hi
    exact (h (hi.symm.trans hj)).elim
  let y := C.glueMorphisms m hm
  have hy (i : G) : C.f i ≫ y = m i := C.ι_glueMorphisms m hm i
  have hw : y ≫ Z.hom = T.hom := by
    apply C.hom_ext
    intro i
    rw [← Category.assoc, hy i]
    exact (Category.assoc _ _ _).trans (congrArg (C.f i ≫ ·) (Over.w (φ i)))
  refine ⟨Over.homMk y hw, ?_⟩
  intro U f i hf
  have hr : Set.range f.left ⊆ Set.range (C.f i) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨f.left z, DFunLike.congr_fun hf z⟩, rfl⟩
  apply Over.OverMorphism.ext
  change f.left ≫ y = f.left ≫ (φ i).left
  have : IsOpenImmersion (C.f i) := C.map_prop i
  have he := congrArg (IsOpenImmersion.lift (C.f i) f.left hr ≫ ·) (hy i)
  simpa only [m, ← Category.assoc, IsOpenImmersion.lift_fac] using he

/-- The morphism glued from the morphisms prescribed on the fibres. -/
def glue (d : LocallyConstant T.left G) (φ : G → (T ⟶ Z)) : T ⟶ Z :=
  (exists_glue d φ).choose

theorem comp_glue_of_eq (d : LocallyConstant T.left G) (φ : G → (T ⟶ Z)) (f : U ⟶ T) (i : G)
    (hf : d.comap f.left.base.hom = LocallyConstant.const U.left i) :
    f ≫ glue d φ = f ≫ φ i :=
  (exists_glue d φ).choose_spec f i hf

variable [Finite G]

/-- The section of the constant scheme which lies in the summand labelled by the value of
a locally constant function. -/
def sectionOf (d : LocallyConstant T.left G) : T ⟶ space S G :=
  glue d (point T)

theorem comp_sectionOf_of_eq (d : LocallyConstant T.left G) (f : U ⟶ T) (i : G)
    (hf : d.comap f.left.base.hom = LocallyConstant.const U.left i) :
    f ≫ sectionOf d = point U i := by
  rw [sectionOf, comp_glue_of_eq d _ f i hf, comp_point]

@[simp]
theorem sectionOf_const (i : G) : sectionOf (LocallyConstant.const T.left i) = point T i := by
  simpa only [Category.id_comp] using
    comp_sectionOf_of_eq (LocallyConstant.const T.left i) (𝟙 T) i rfl

/-- Restriction of the section along a morphism of tests. -/
theorem comp_sectionOf (f : U ⟶ T) (d : LocallyConstant T.left G) :
    f ≫ sectionOf d = sectionOf (d.comap f.left.base.hom) := by
  apply hom_ext_of_const (d.comap f.left.base.hom)
  intro V g i hi
  rw [← Category.assoc, comp_sectionOf_of_eq d (g ≫ f) i hi, comp_sectionOf_of_eq _ g i hi]

/-- Distinct summands of the constant scheme do not meet. -/
theorem eq_of_mem_range {x : (space S G).left} {i j : G}
    (hi : x ∈ Set.range (sectionHom S (G := G) i))
    (hj : x ∈ Set.range (sectionHom S (G := G) j)) : i = j := by
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have := (sigmaι_eq_iff (fun _ : G => S) j i b a).mp hb
  exact (congrArg Sigma.fst this).symm

/-- The value at a point lies in the summand labelled by the value of the function. -/
theorem sectionOf_apply_mem (d : LocallyConstant T.left G) (t : T.left) :
    (sectionOf d).left t ∈ Set.range (sectionHom S (G := G) (d t)) := by
  have h := congrArg (fun g => g.left) (comp_sectionOf_of_eq d (fibreHom d (d t)) (d t)
    (comap_fibreHom d (d t)))
  have h' := congrArg
    (fun g : (Over.mk ((fibre d (d t)).ι ≫ T.hom)).left ⟶ (space S G).left => g ⟨t, rfl⟩) h
  simp [fibreHom, point] at h'
  exact ⟨T.hom t, h'.symm⟩

theorem sectionOf_injective : Function.Injective (sectionOf (S := S) (G := G) (T := T)) := by
  intro d d' h
  ext t
  have h1 := sectionOf_apply_mem d t
  rw [h] at h1
  exact eq_of_mem_range h1 (sectionOf_apply_mem d' t)

/-- The label of the summand containing a point of the constant scheme. -/
def label (x : (space S G).left) : G :=
  (sigmaOpenCover (fun _ : G => S)).idx x

theorem mem_range_label (x : (space S G).left) :
    x ∈ Set.range (sectionHom S (G := G) (label x)) :=
  (sigmaOpenCover (fun _ : G => S)).covers x

theorem label_eq_of_mem {x : (space S G).left} {i : G}
    (h : x ∈ Set.range (sectionHom S (G := G) i)) : label x = i :=
  eq_of_mem_range (mem_range_label x) h

/-- The locally constant function of summand labels along a section. -/
def labels (y : T ⟶ space S G) : LocallyConstant T.left G where
  toFun t := label (y.left t)
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro i
    have : (fun t => label (y.left t)) ⁻¹' {i} =
        y.left.base ⁻¹' Set.range (sectionHom S (G := G) i) := by
      ext t
      exact ⟨fun h => h ▸ mem_range_label (y.left t), fun h => label_eq_of_mem h⟩
    rw [this]
    have : IsOpenImmersion (sectionHom S (G := G) i) :=
      inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : G => S) i))
    exact (sectionHom S (G := G) i).isOpenEmbedding.isOpen_range.preimage
      y.left.base.hom.continuous

theorem sectionOf_labels (y : T ⟶ space S G) : sectionOf (labels y) = y := by
  apply hom_ext_of_const (labels y)
  intro U f i hi
  rw [comp_sectionOf_of_eq _ f i hi]
  have hr : Set.range (f ≫ y).left ⊆ Set.range (sectionHom S (G := G) i) := by
    rintro _ ⟨z, rfl⟩
    have hz : label (y.left (f.left z)) = i := DFunLike.congr_fun hi z
    rw [← hz]
    exact mem_range_label _
  have : IsOpenImmersion (sectionHom S (G := G) i) :=
    inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : G => S) i))
  let g := IsOpenImmersion.lift (sectionHom S (G := G) i) (f ≫ y).left hr
  have hg : g ≫ sectionHom S i = (f ≫ y).left := IsOpenImmersion.lift_fac _ _ _
  have hgU : g = U.hom := by
    have := congrArg (· ≫ (space S G).hom) hg
    simpa only [Category.assoc, sectionHom_hom, Category.comp_id, Over.comp_left,
      Over.w] using this
  apply Over.OverMorphism.ext
  change U.hom ≫ sectionHom S i = (f ≫ y).left
  rw [← hgU, hg]

/-- Sections of the constant scheme are the locally constant functions to the labels. -/
def sectionEquiv : LocallyConstant T.left G ≃ (T ⟶ space S G) where
  toFun := sectionOf
  invFun := labels
  left_inv d := sectionOf_injective (sectionOf_labels (sectionOf d))
  right_inv := sectionOf_labels

section Group

variable [Group G]

theorem sectionOf_mul (d d' : LocallyConstant T.left G) :
    (sectionOf (d * d') : T ⟶ (group S G).X) = sectionOf d * sectionOf d' := by
  apply hom_ext_of_const d
  intro U f i hi
  apply hom_ext_of_const (d'.comap f.left.base.hom)
  intro V g j hj
  have hi' : d.comap (g ≫ f).left.base.hom = LocallyConstant.const V.left i :=
    congrArg (fun k : LocallyConstant U.left G => k.comap g.left.base.hom) hi
  have hp : (d * d').comap (g ≫ f).left.base.hom = LocallyConstant.const V.left (i * j) := by
    ext z
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hi' z) (DFunLike.congr_fun hj z)
  rw [← Category.assoc, ← Category.assoc, comp_sectionOf_of_eq _ _ _ hp, MonObj.comp_mul,
    comp_sectionOf_of_eq _ _ _ hi', comp_sectionOf_of_eq _ (g ≫ f) j hj,
    point_mul]

/-- Sections of the constant group scheme form the group of locally constant functions. -/
def sectionMulEquiv : LocallyConstant T.left G ≃* (T ⟶ (group S G).X) where
  toEquiv := sectionEquiv
  map_mul' := sectionOf_mul

@[simp]
theorem sectionMulEquiv_apply (d : LocallyConstant T.left G) :
    sectionMulEquiv d = (sectionOf d : T ⟶ (group S G).X) := rfl

end Group

end Langlands.GroupScheme.ConstantFinite
