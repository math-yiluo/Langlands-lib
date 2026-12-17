import Langlands.AlgebraicGeometry.Stacks.DiagonalLocus
import Langlands.AlgebraicGeometry.AlgebraicSpace.OpenSubspaceGeometry

/-! # Images of smooth presentations on stack points -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck
open Langlands.CategoryTheory

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Stacks.PointGeometry

variable {S : Scheme.{u}} {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
  {U V T : Over S}

open AlgebraicSpace

variable {ξ : Obj F U} {η : Obj F T} {P : Over T.left}
  (a : (schemeYoneda T.left).obj P ⟶ pointFiberPresheaf F ξ η)

/-- The map into the presenting scheme given by a chart of a point fibre. -/
def chartMap : P.left ⟶ U.left :=
  (show PointFiberPoints F ξ η P from uliftYonedaEquiv.{u + 1} a).1.left

lemma chartMap_comp {Z : Over T.left} (f : Z ⟶ P) :
    chartMap ((schemeYoneda T.left).map f ≫ a) = f.left ≫ chartMap a := by
  have h : uliftYonedaEquiv.{u + 1} ((schemeYoneda T.left).map f ≫ a) =
      (pointFiberPresheaf F ξ η).map f.op (uliftYonedaEquiv.{u + 1} a) := by
    exact (uliftYonedaEquiv_naturality a f.op).symm
  unfold chartMap
  rw [h]
  rfl

lemma chartMap_apply {Z : Over T.left} (f : Z ⟶ P) :
    (show PointFiberPoints F ξ η Z from a.app (op Z) (ULift.up f)).1.left =
      f.left ≫ chartMap a := by
  rw [← chartMap_comp a f]
  unfold chartMap
  rw [uliftYonedaEquiv_comp, uliftYonedaEquiv_uliftYoneda_map]

lemma chartMap_points (z : P.left) : pt ξ (chartMap a z) = pt η (P.hom z) := by
  let p : PointFiberPoints F ξ η P := uliftYonedaEquiv.{u + 1} a
  exact pt_eq p.1 (down T P) p.2 z

lemma chartMap_lift (ha : IsSurjective a) {Z : Over T.left} (x : PointFiberPoints F ξ η Z)
    (z : Z.left) : ∃ p : P.left, chartMap a p = x.1.left z ∧ P.hom p = Z.hom z := by
  let b : (schemeYoneda T.left).obj Z ⟶ pointFiberPresheaf F ξ η := uliftYonedaEquiv.{u+1}.symm x
  let hr := ha.representable
  let f := hr.fst' b
  let g := hr.snd b
  have hg : Surjective g.left := ha.projection b _ _ (hr.isPullback b)
  obtain ⟨w, hw⟩ := hg.surj z
  have eq : f.left ≫ chartMap a = g.left ≫ chartMap b := by
    rw [← chartMap_comp, ← chartMap_comp]
    exact congrArg chartMap (hr.isPullback' b).w
  have eq' : chartMap b = x.1.left := by
    unfold chartMap b
    rw [Equiv.apply_symm_apply]
  refine ⟨f.left w, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, eq, eq', Scheme.Hom.comp_apply, hw]
    rfl
  · rw [← Scheme.Hom.comp_apply, Over.w f, ← Over.w g, Scheme.Hom.comp_apply, hw]

lemma preimage_image [∀ A, IsGroupoid (Obj F A)] (ha : IsSurjective a) (O : Set U.left) :
    pt η ⁻¹' (pt ξ '' O) = P.hom '' (chartMap a ⁻¹' O) := by
  ext t
  constructor
  · rintro ⟨u, hu, e⟩
    obtain ⟨W, f, g, w, hf, hg, ⟨i⟩⟩ := refine_eq e
    let Z := Over.mk g.left
    let x : PointFiberPoints F ξ η Z := ⟨adjust g ≫ f,
      PseudofunctorPointFiber.pullIso i (adjust g) _ _ rfl (adjust_comp g)⟩
    obtain ⟨p, hp, ht⟩ := chartMap_lift a ha x w
    exact ⟨p, show chartMap a p ∈ O from (hp.trans hf).symm ▸ hu, ht.trans hg⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, hp, chartMap_points a p⟩

lemma presentation_surj (h : IsPresentation F (@Smooth) ξ) : Function.Surjective (pt ξ) := by
  intro p
  induction p using points_induction with
  | h X x =>
    obtain ⟨Y, ⟨e⟩, P, a, _, _, _, hs⟩ := h X.base X.fiber
    obtain ⟨z, hz⟩ := hs.surj x
    exact ⟨_, (chartMap_points (a ≫ e.hom) z).trans (congrArg (pointOf X) hz)⟩

lemma presentation_open [∀ A, IsGroupoid (Obj F A)] (h : IsPresentation F (@Smooth) ξ) :
    IsOpenMap (pt ξ) := by
  intro O hO
  rw [← isClosed_compl_iff, isClosed_points_iff]
  rintro ⟨T, η⟩
  obtain ⟨Y, ⟨e⟩, P, a, _, hs, hp, _⟩ := h T η
  rw [Set.preimage_compl, isClosed_compl_iff, preimage_image _ (hs.comp_iso e)]
  exact P.hom.isOpenMap _ (hO.preimage (chartMap _).continuous)

lemma surjective_of_chart [∀ A, IsGroupoid (Obj F A)] (ha : IsSurjective a)
    (h : Function.Surjective (pt ξ)) : Surjective P.hom := by
  constructor
  intro t
  have ht : t ∈ pt η ⁻¹' (pt ξ '' Set.univ) := by simp [h.range_eq]
  rw [preimage_image a ha] at ht
  obtain ⟨p, _, hp⟩ := ht
  exact ⟨p, hp⟩

section Restriction

open PseudofunctorPointFiberAtlasRestriction AlgebraicSpace.OpenSubfunctorLifting

variable (j : V ⟶ U) {X : AlgebraicSpace T.left} (e : X.presheaf ≅ pointFiberPresheaf F ξ η)

/-- Send the point fibre of a restricted family into the original space. -/
def restriction : pointFiberPresheaf F (pull j ξ) η ⟶ X.presheaf :=
  Functor.whiskerLeft T.iteratedSliceBackward.op (presheafMap F j ξ η) ≫ e.inv

lemma restriction_mono [Mono j] : Mono (restriction j e) := by
  have : ∀ Z, Mono ((restriction j e).app Z) := by
    intro Z
    apply (mono_iff_injective _).mpr
    exact (e.app Z).toEquiv.symm.injective.comp (mapPoints_injective F j ξ η _)
  exact NatTrans.mono_of_mono_app _

lemma mem_restriction [AlgebraicGeometry.IsOpenImmersion j.left] {Z : Over T.left}
    (x : X.presheaf.obj (op Z)) :
    x ∈ (Subfunctor.range (restriction j e)).obj (op Z) ↔
      Set.range (show PointFiberPoints F ξ η Z from e.hom.app (op Z) x).1.left ⊆
        Set.range j.left := by
  rw [← factors_through_open_iff]
  let y : PointFiberPoints F ξ η Z := e.hom.app (op Z) x
  have h : x ∈ (Subfunctor.range (restriction j e)).obj (op Z) ↔
      ∃ z : PointFiberPoints F (pull j ξ) η Z,
        mapPoints F j ξ η (T.iteratedSliceBackward.obj Z) z = y := by
    apply exists_congr
    intro z
    exact (e.app (op Z)).toEquiv.symm_apply_eq
  rw [h]
  change _ ↔ ∃ b, b ≫ j = y.1
  generalize y = p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.1, rfl⟩
  · rcases p with ⟨b, i⟩
    rintro ⟨c, rfl⟩
    exact ⟨⟨c, (atlasComparison F j ξ c).symm ≪≫ i⟩, by simp [mapPoints]⟩

lemma restriction_open [AlgebraicGeometry.IsOpenImmersion j.left] :
    AlgebraicSpace.IsOpenImmersion (Subfunctor.range (restriction j e)).ι := by
  let A := Subfunctor.range (restriction j e)
  let := MorphismProperty.RespectsIso.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u})
    (Over.forget T.left)
  apply MorphismProperty.relative.of_exists
  intro P g
  let O : P.left.Opens := ⟨chartMap (g ≫ e.hom) ⁻¹' Set.range j.left,
    j.left.isOpenEmbedding.isOpen_range.preimage (chartMap _).continuous⟩
  let R : Over T.left := Over.mk (O.ι ≫ P.hom)
  let i : R ⟶ P := Over.homMk O.ι
  have hi : AlgebraicGeometry.IsOpenImmersion i.left :=
    inferInstanceAs (AlgebraicGeometry.IsOpenImmersion O.ι)
  have hr : Subfunctor.range ((schemeYoneda T.left).map i) = A.preimage g := by
    ext Z x
    obtain ⟨f⟩ := x
    change (∃ z : ULift (Z.unop ⟶ R), ULift.up (z.down ≫ i) = ULift.up f) ↔
      g.app (op Z.unop) (ULift.up f) ∈ (Subfunctor.range (restriction j e)).obj (op Z.unop)
    rw [mem_restriction]
    have eq := chartMap_apply (g ≫ e.hom) f
    change _ ↔ Set.range (show PointFiberPoints F ξ η Z.unop from
      (g ≫ e.hom).app (op Z.unop) (ULift.up f)).1.left ⊆ _
    rw [eq, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.image_subset_iff]
    change _ ↔ Set.range f.left ⊆ (O : Set P.left)
    have he : Set.range i.left = (O : Set P.left) := Scheme.Opens.range_ι O
    rw [← he, ← factors_through_open_iff i f]
    constructor
    · rintro ⟨⟨z⟩, hz⟩
      exact ⟨z, ULift.up_injective hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨ULift.up z, congrArg ULift.up hz⟩
  have hle : Subfunctor.range ((schemeYoneda T.left).map i ≫ g) ≤ A := by
    rw [Subfunctor.range_comp, Subfunctor.image_le_iff, hr]
  let b := Subfunctor.lift _ hle
  have : Mono i := Over.mono_of_mono_left i
  exact ⟨R, b, i, isPullback_subfunctor_of_range A b _ g (Subfunctor.lift_ι _ hle) hr, hi⟩

attribute [local instance] MorphismProperty.relative_isStableUnderBaseChange

lemma restrict_presentation [∀ A, IsGroupoid (Obj F A)]
    [AlgebraicGeometry.IsOpenImmersion j.left] (h : IsPresentation F (@Smooth) ξ)
    (hs : Function.Surjective (pt (pull j ξ))) : IsPresentation F (@Smooth) (pull j ξ) := by
  intro T η
  obtain ⟨X, ⟨e⟩, P, a, ha, has, hp, _⟩ := h T η
  have : Mono j := Over.mono_of_mono_left _
  have := restriction_mono j e
  let A := Subfunctor.range (restriction j e)
  have hA := restriction_open j e
  let Y := OpenSubspaceGeometry.openSubspace X A hA
  let i : Y.presheaf ≅ pointFiberPresheaf F (pull j ξ) η :=
    (asIso (Subfunctor.toRange (restriction j e))).symm
  let hr := hA.rep
  let R := hr.pullback a
  let b := hr.fst a
  have hb : IsEtale b := MorphismProperty.of_isPullback
    (P := (MorphismProperty.inverseImage (@Etale.{u}) (Over.forget T.left)).relative
      (schemeYoneda T.left)) (hr.isPullback a).flip ha
  have hbs : IsSurjective b := MorphismProperty.of_isPullback
    (P := (MorphismProperty.inverseImage (@Surjective.{u}) (Over.forget T.left)).relative
      (schemeYoneda T.left)) (hr.isPullback a).flip has
  refine ⟨Y, ⟨i⟩, R, b, hb, hbs, ?_, surjective_of_chart _ (hbs.comp_iso i) hs⟩
  have : AlgebraicGeometry.IsOpenImmersion (hr.snd a).left := hA.property_snd a
  rw [← Over.w (hr.snd a)]
  infer_instance

end Restriction

/-- A finite type presentation over a compact base gives a compact space of points. -/
lemma compact_points [CompactSpace S] (h : FiniteTypeStack F) : CompactSpace (Points F) := by
  obtain ⟨U, ξ, hξ, _, hq⟩ := h
  have := QuasiCompact.compactSpace_of_compactSpace U.hom
  exact (presentation_surj hξ).compactSpace (continuous_pointOf _)

/-- Shrink a locally finite type presentation to a finite type presentation. -/
lemma finiteType_of_compact [∀ A, IsGroupoid (Obj F A)] [QuasiSeparatedSpace S]
    [CompactSpace (Points F)] (h : LocallyOfFiniteTypeStack F) : FiniteTypeStack F := by
  obtain ⟨U, ξ, hξ, hf⟩ := h
  have hex (x : U.left) : ∃ O : U.left.Opens, IsAffineOpen O ∧ x ∈ O := by
    obtain ⟨O, ha, hx, _⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    exact ⟨O, ha, hx⟩
  choose O ha hx using hex
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => pt ξ '' (O x : Set U.left)) (fun x => presentation_open hξ _ (O x).isOpen)
    (by
      intro p _
      obtain ⟨x, rfl⟩ := presentation_surj hξ p
      exact Set.mem_iUnion.mpr ⟨x, x, hx x, rfl⟩)
  let D : U.left.Opens := ⟨⋃ x ∈ I, (O x : Set U.left),
    isOpen_iUnion fun x => isOpen_iUnion fun _ => (O x).isOpen⟩
  have hc : IsCompact (D : Set U.left) := I.isCompact_biUnion fun x _ => (ha x).isCompact
  let V := Over.mk (D.ι ≫ U.hom)
  let i : V ⟶ U := Over.homMk D.ι
  have : AlgebraicGeometry.IsOpenImmersion i.left :=
    inferInstanceAs (AlgebraicGeometry.IsOpenImmersion D.ι)
  have : CompactSpace V.left := isCompact_iff_compactSpace.mp hc
  refine ⟨V, pull i ξ, restrict_presentation i hξ ?_,
    inferInstanceAs (LocallyOfFiniteType (D.ι ≫ U.hom)), inferInstance⟩
  intro p
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hI (Set.mem_univ p))
  obtain ⟨hxi, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
  have hyD : y ∈ D := Set.mem_iUnion₂.mpr ⟨x, hxi, hy⟩
  obtain ⟨z, hz⟩ := (show y ∈ Set.range i.left from (Scheme.Opens.range_ι D).symm ▸ hyD)
  exact ⟨z, (pointOf_pullback i ξ z).trans (congrArg (pt ξ) hz)⟩

end Langlands.AlgebraicGeometry.Stacks.PointGeometry
