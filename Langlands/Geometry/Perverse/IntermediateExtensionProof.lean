import Langlands.Geometry.Perverse.IntermediateExtension
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! # The image of the comparison of fully faithful adjoints -/

noncomputable section

universe u₁ u₂ v₁ v₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace Langlands.Geometry.Perverse

section Detection

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {J : C ⥤ D} [J.IsLeftAdjoint] [J.IsRightAdjoint]

private theorem imageKilled {X Y : C} (f : X ⟶ Y) (h : J.map f = 0) :
    IsZero (J.obj (image f)) := by
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (J.map (factorThruImage f))).mp
  apply (cancel_mono (J.map (image.ι f))).mp
  simp only [Category.comp_id, comp_zero, zero_comp, ← J.map_comp, image.fac, h]

theorem NoBoundary.zero_to {X Y : C} (hY : NoBoundary J Y) (f : X ⟶ Y)
    (h : J.map f = 0) : f = 0 := by
  have hi := (hY _ (imageKilled f h)).1 (image.ι f)
  exact (image.fac f).symm.trans (by rw [hi, comp_zero])

theorem NoBoundary.zero_from {X Y : C} (hX : NoBoundary J X) (f : X ⟶ Y)
    (h : J.map f = 0) : f = 0 := by
  have he := (hX _ (imageKilled f h)).2 (factorThruImage f)
  exact (image.fac f).symm.trans (by rw [he, zero_comp])

theorem NoBoundary.epi_of_map {X Y : C} (hY : NoBoundary J Y) (f : X ⟶ Y)
    [Epi (J.map f)] : Epi f := by
  rw [epi_iff_cancel_zero]
  intro Z g hg
  apply hY.zero_from
  exact (cancel_epi (J.map f)).mp (by rw [← J.map_comp, hg, J.map_zero, comp_zero])

theorem NoBoundary.mono_of_map {X Y : C} (hX : NoBoundary J X) (f : X ⟶ Y)
    [Mono (J.map f)] : Mono f := by
  rw [mono_iff_cancel_zero]
  intro Z g hg
  apply hX.zero_to
  exact (cancel_mono (J.map f)).mp (by rw [← J.map_comp, hg, J.map_zero, zero_comp])

theorem NoBoundary.simple {X : C} (hX : NoBoundary J X) [Simple (J.obj X)] : Simple X := by
  constructor
  intro Y f hf
  constructor
  · intro hi h
    apply id_nonzero (J.obj X)
    rw [← J.map_id, ← IsIso.inv_hom_id f, J.map_comp, congrArg J.map h, J.map_zero, comp_zero]
  · intro hn
    have : IsIso (J.map f) := isIso_of_mono_of_nonzero fun hz ↦ hn (hX.zero_to f hz)
    have : Epi f := hX.epi_of_map f
    exact isIso_of_mono_of_epi f

private theorem simpleBoundary (X : C) [Simple X] (hX : ¬ IsZero (J.obj X)) :
    NoBoundary J X := by
  intro Z hZ
  constructor
  · intro f
    by_contra hf
    have : Epi f := epi_of_nonzero_to_simple hf
    exact hX (hZ.of_epi (J.map f))
  · intro f
    by_contra hf
    have : Mono f := Abelian.mono_of_kernel_ι_eq_zero f (kernel_zero_of_nonzero_from_simple hf)
    exact hX (hZ.of_mono (J.map f))

end Detection

section Image

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {L R : D ⥤ C} {J : C ⥤ D} (t : Adjunction.Triple L J R)
  [L.Full] [L.Faithful]

private def comparisonArrow : D ⥤ Arrow C where
  obj Y := Arrow.mk (t.leftToRight.app Y)
  map {Y Z} f := Arrow.homMk (L.map f) (R.map f) (t.leftToRight.naturality f)
  map_id Y := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- The image of the canonical natural transformation `L ⟶ R`. -/
def intermediateExtensionFunctor : D ⥤ C := comparisonArrow t ⋙ im

/-- The epimorphism to the intermediate extension. -/
def intermediateProjection : L ⟶ intermediateExtensionFunctor t where
  app Y := factorThruImage (t.leftToRight.app Y)
  naturality _ _ f := (image.factor_map ((comparisonArrow t).map f)).symm

/-- The monomorphism from the intermediate extension. -/
def intermediateInclusion : intermediateExtensionFunctor t ⟶ R where
  app Y := image.ι (t.leftToRight.app Y)
  naturality _ _ f := image.map_ι ((comparisonArrow t).map f)

instance (Y : D) : Epi ((intermediateProjection t).app Y) :=
  inferInstanceAs (Epi (factorThruImage (t.leftToRight.app Y)))

instance (Y : D) : Mono ((intermediateInclusion t).app Y) :=
  inferInstanceAs (Mono (image.ι (t.leftToRight.app Y)))

theorem intermediate_fac (Y : D) :
    (intermediateProjection t).app Y ≫ (intermediateInclusion t).app Y =
      t.leftToRight.app Y := image.fac _

omit [Abelian C] in
theorem comparison_normalized (Y : D) :
    t.adj₁.unit.app Y ≫ J.map (t.leftToRight.app Y) ≫ t.adj₂.counit.app Y = 𝟙 Y := by
  rw [t.leftToRight_app, ← R.map_inv, J.map_comp, Category.assoc _ _ (t.adj₂.counit.app Y)]
  erw [t.adj₂.counit.naturality (inv (t.adj₁.unit.app Y))]
  simp

theorem intermediate_noBoundary (Y : D) :
    NoBoundary J ((intermediateExtensionFunctor t).obj Y) := by
  intro Z hZ
  constructor
  · intro f
    apply (cancel_mono ((intermediateInclusion t).app Y)).mp
    apply (t.adj₂.homEquiv Z Y).symm.injective
    exact hZ.eq_of_src _ _
  · intro f
    apply (cancel_epi ((intermediateProjection t).app Y)).mp
    apply (t.adj₁.homEquiv Y Z).injective
    exact hZ.eq_of_tgt _ _

variable [Abelian D] [R.Full] [R.Faithful]

/-- Restricting the intermediate extension recovers the original object naturally. -/
def intermediateRestrictIso : intermediateExtensionFunctor t ⋙ J ≅ 𝟭 D := by
  have := t.adj₁.isRightAdjoint
  have hi (Y : D) : IsIso (J.map ((intermediateInclusion t).app Y)) := by
    have hn := comparison_normalized t Y
    have hc : IsIso (J.map (t.leftToRight.app Y)) := by
      apply (isIso_comp_right_iff _ (t.adj₂.counit.app Y)).mp
      apply (isIso_comp_left_iff (t.adj₁.unit.app Y) _).mp
      rw [hn]
      exact inferInstanceAs (IsIso (𝟙 Y))
    rw [← intermediate_fac, J.map_comp] at hc
    have := epi_of_epi (J.map ((intermediateProjection t).app Y))
      (J.map ((intermediateInclusion t).app Y))
    exact isIso_of_mono_of_epi _
  exact NatIso.ofComponents (fun Y ↦ asIso (J.map ((intermediateInclusion t).app Y)) ≪≫
    asIso (t.adj₂.counit.app Y)) (by
      intro Y Z f
      change J.map ((intermediateExtensionFunctor t).map f) ≫
          J.map ((intermediateInclusion t).app Z) ≫ t.adj₂.counit.app Z =
        (J.map ((intermediateInclusion t).app Y) ≫ t.adj₂.counit.app Y) ≫ f
      rw [← Category.assoc, ← J.map_comp, (intermediateInclusion t).naturality, J.map_comp,
        Category.assoc, Category.assoc]
      erw [t.adj₂.counit.naturality f]
      rfl)

theorem intermediate_full_faithful :
    (intermediateExtensionFunctor t).Full ∧ (intermediateExtensionFunctor t).Faithful := by
  let I := intermediateExtensionFunctor t
  have H : (I ⋙ J).FullyFaithful :=
    (Functor.FullyFaithful.id D).ofIso (intermediateRestrictIso t).symm
  refine ⟨⟨?_⟩, ⟨fun {X Y} _ _ h ↦ (H.map_bijective X Y).1 (congrArg J.map h)⟩⟩
  intro X Y f
  obtain ⟨g, hg : J.map (I.map g) = J.map f⟩ := (H.map_bijective X Y).2 (J.map f)
  refine ⟨g, ?_⟩
  apply (cancel_mono ((intermediateInclusion t).app Y)).mp
  apply (t.adj₂.homEquiv (I.obj X) Y).symm.injective
  change J.map (I.map g ≫ _) ≫ _ = J.map (f ≫ _) ≫ _
  rw [J.map_comp, J.map_comp, hg]

/-- The adjunction counit and unit give another image factorization on
objects without boundary subobjects or quotients. -/
theorem iso_intermediate_of_noBoundary (X : C) (hX : NoBoundary J X) :
    Nonempty (X ≅ (intermediateExtensionFunctor t).obj (J.obj X)) := by
  have := t.adj₁.isRightAdjoint
  have := t.adj₂.isLeftAdjoint
  have := hX.epi_of_map (t.adj₁.counit.app X)
  have := strongEpi_of_epi (t.adj₁.counit.app X)
  have := hX.mono_of_map (t.adj₂.unit.app X)
  let F : StrongEpiMonoFactorisation (t.leftToRight.app (J.obj X)) :=
    { I := X
      e := t.adj₁.counit.app X
      m := t.adj₂.unit.app X
      fac := t.leftToRight_app_obj.symm }
  exact ⟨IsImage.isoExt F.toMonoIsImage (Image.isImage _)⟩

include t in
omit [R.Full] [R.Faithful] in
theorem simple_restrict_iff (X : C) :
    Simple X ∧ ¬ IsZero (J.obj X) ↔ NoBoundary J X ∧ Simple (J.obj X) := by
  have := t.adj₁.isRightAdjoint
  have := t.adj₂.isLeftAdjoint
  constructor
  · rintro ⟨hs, hn⟩
    refine ⟨simpleBoundary X hn, ⟨?_⟩⟩
    intro Y f hf
    constructor
    · intro hi hz
      apply hn
      rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id f]
      exact (congrArg (fun g ↦ inv f ≫ g) hz).trans comp_zero
    · intro h
      let g := (t.adj₁.homEquiv Y X).symm f
      have he : t.adj₁.unit.app Y ≫ J.map g = f := (t.adj₁.homEquiv Y X).apply_symm_apply f
      have hg : g ≠ 0 := by
        intro h'
        apply h
        rw [← he, h', J.map_zero, comp_zero]
      have : Epi g := epi_of_nonzero_to_simple hg
      have : Epi f := by rw [← he]; infer_instance
      exact isIso_of_mono_of_epi _
  · rintro ⟨hb, hs⟩
    exact ⟨hb.simple, Simple.not_isZero _⟩

theorem intermediate_property :
    IsIntermediateExtension J (intermediateExtensionFunctor t) := by
  obtain ⟨hf, hi⟩ := intermediate_full_faithful t
  refine ⟨⟨intermediateRestrictIso t⟩, hf, hi, intermediate_noBoundary t,
    iso_intermediate_of_noBoundary t, ?_, simple_restrict_iff t⟩
  intro Y hY
  exact ((simple_restrict_iff t _).mpr
    ⟨intermediate_noBoundary t Y, (Simple.iff_of_iso ((intermediateRestrictIso t).app Y)).mpr hY⟩).1

end Image

theorem intermediateExtension : IntermediateExtensionStatement.{u₁, u₂, v₁, v₂} := by
  intro C D _ _ _ _ J L R a b _ _
  have := a.fullyFaithfulLOfIsIsoUnit.full
  have := a.fullyFaithfulLOfIsIsoUnit.faithful
  have := b.fullyFaithfulROfIsIsoCounit.full
  have := b.fullyFaithfulROfIsIsoCounit.faithful
  let t : Adjunction.Triple L J R := ⟨a, b⟩
  refine ⟨_, intermediateProjection t, intermediateInclusion t, ?_, intermediate_property t⟩
  intro Y
  exact ⟨inferInstance, inferInstance, by rw [intermediate_fac]; exact comparison_normalized t Y⟩

end Langlands.Geometry.Perverse
