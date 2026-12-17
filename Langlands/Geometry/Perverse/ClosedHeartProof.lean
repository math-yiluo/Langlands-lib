import Langlands.Geometry.Perverse.ClosedHeart
import Langlands.Geometry.Perverse.ClosedImageProof
import Langlands.Geometry.Perverse.OpenHeartProof

/-! # Simplicity and closed direct image -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

section Subobjects

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [Abelian D]
  (I : C ⥤ D) [I.Full] [I.Faithful] [I.PreservesZeroMorphisms]
  (h : ∀ (X : C) (Y : D) (f : Y ⟶ I.obj X),
    Mono f → ∃ Z : C, Nonempty (I.obj Z ≅ Y))

include h in
private theorem preservesMonoOfSubobjects : I.PreservesMonomorphisms where
  preserves {X Y} f hf := by
    apply Abelian.mono_of_kernel_ι_eq_zero
    let g := kernel.ι (I.map f)
    obtain ⟨Z, ⟨e⟩⟩ := h X _ g inferInstance
    let k := I.preimage (e.hom ≫ g)
    have hk : I.map k = e.hom ≫ g := I.map_preimage _
    have h0 : k ≫ f = 0 := by
      apply I.map_injective
      rw [I.map_comp, hk, Category.assoc, I.map_zero, kernel.condition, comp_zero]
    have hk0 : k = 0 := (cancel_mono f).mp (h0.trans zero_comp.symm)
    change g = 0
    apply (cancel_epi e.hom).mp
    rw [← hk, hk0, I.map_zero, comp_zero]

include h in
/-- A fully faithful functor whose image is closed under subobjects
preserves and reflects simple objects. -/
theorem simple_iff_of_subobjects (X : C) : Simple (I.obj X) ↔ Simple X := by
  have := preservesMonoOfSubobjects I h
  refine ⟨fun _ ↦ I.simple_of_simple_obj X, fun _ ↦ ⟨?_⟩⟩
  intro Y f hf
  obtain ⟨Z, ⟨e⟩⟩ := h X Y f hf
  let k := I.preimage (e.hom ≫ f)
  have hk : I.map k = e.hom ≫ f := I.map_preimage _
  have : Mono (I.map k) := hk.symm ▸ inferInstanceAs (Mono (e.hom ≫ f))
  have : Mono k := I.mono_of_mono_map inferInstance
  rw [← isIso_comp_left_iff e.hom f, ← hk, isIso_iff_of_reflects_iso k I,
    Simple.mono_isIso_iff_nonzero, ne_eq, ← I.map_eq_zero_iff, hk]
  exact not_congr ⟨fun he ↦ (cancel_epi e.hom).mp (he.trans comp_zero.symm),
    fun he ↦ by rw [he, comp_zero]⟩

end Subobjects

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  (r : PushStable ℓ i) (b : ClosedBounds ℓ i r)

/-- Closed direct image restricted to the hearts is fully faithful. -/
def fullyFaithfulPushHeart : (pushHeart ℓ i r b).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := (heart ℓ X).ι)
    ((ObjectProperty.fullyFaithfulι (heart ℓ Z)).comp (fullyFaithfulClosedPush ℓ i r))

instance pushHeart_preservesZeroMorphisms : (pushHeart ℓ i r b).PreservesZeroMorphisms where
  map_zero A B := by
    have := (pullPush ℓ i r).isRightAdjoint
    apply ObjectProperty.hom_ext
    exact (push ℓ i r).map_zero A.obj B.obj

theorem closedSupport_subset_iff_pushHeart [TopologicalSpace.NoetherianSpace X]
    (K : Heart ℓ X) : closedSupport ℓ K.obj ⊆ Set.range i.base ↔
      ∃ L : Heart ℓ Z, Nonempty ((pushHeart ℓ i r b).obj L ≅ K) := by
  rw [closedSupport_subset_iff_isIso ℓ i r K.obj]
  constructor
  · intro h
    let A := (pull ℓ i).obj K.obj
    let e : K.obj ≅ (push ℓ i r).obj A := asIso ((pullPush ℓ i r).unit.app K.obj)
    have hA : heart ℓ Z A :=
      ⟨(b A 0).1.mp ((le ℓ X 0).prop_of_iso e K.property.1),
       (b A 0).2.mp ((ge ℓ X 0).prop_of_iso e K.property.2)⟩
    exact ⟨⟨A, hA⟩, ⟨ObjectProperty.isoMk _ e.symm⟩⟩
  · rintro ⟨L, ⟨e⟩⟩
    have := (fullyFaithfulClosedPush ℓ i r).full
    have := (fullyFaithfulClosedPush ℓ i r).faithful
    exact (pullPush ℓ i r).isIso_unit_app_of_iso (X := L.obj) ((heart ℓ X).ι.mapIso e.symm)

set_option maxHeartbeats 1000000 in
theorem closedHeart : ClosedHeartStatement.{u} := by
  intro F _ hF ℓ _ hne X Z a _ _ i _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  let : Abelian (Heart ℓ X) :=
    (middleTStructure ℓ X (hasMiddleCut F hF ℓ hne X a 0)).abelianHeartFullSubcategory
  obtain ⟨r, _, b, _⟩ := closedImage F ℓ hne X Z a i
  let I := pushHeart ℓ i r b
  have := (fullyFaithfulPushHeart ℓ i r b).full
  have := (fullyFaithfulPushHeart ℓ i r b).faithful
  have hs := closedSupport_subset_iff_pushHeart ℓ i r b
  refine ⟨r, b, inferInstance, inferInstance, hs, simple_iff_of_subobjects I ?_⟩
  let V : X.Opens := ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hc : Set.range V.ι.base = (Set.range i.base)ᶜ := V.range_ι
  have : TopologicalSpace.NoetherianSpace V.toScheme :=
    V.ι.isOpenEmbedding.isInducing.noetherianSpace
  obtain ⟨_, _, h, L, R, l, _, _, _⟩ := openHeart F hF ℓ hne X V.toScheme a V.ι
  have := l.isRightAdjoint
  have him (K : Heart ℓ X) : IsZero ((restrictHeart ℓ V.ι h).obj K) ↔
      ∃ A : Heart ℓ Z, Nonempty (I.obj A ≅ K) := by
    rw [isZero_heart_iff, ← hs, closedSupport_subset_iff ℓ i V.ι hc]
    rfl
  intro A K f hf
  exact (him K).mp (((him (I.obj A)).mpr ⟨A, ⟨Iso.refl _⟩⟩).of_mono
    ((restrictHeart ℓ V.ι h).map f))

end Langlands.Geometry.Perverse
