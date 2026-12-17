import Langlands.Ngo.Hitchin.ToralLineTwist
import Langlands.Ngo.Hitchin.SmoothCameral
import Langlands.GroupScheme.RelativeLevi.MultiplicationDescent
import Langlands.GroupScheme.ReducedBaseSmooth.Translation

/-! # Smooth cameral parameters from split charts -/

noncomputable section
universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {P : RootDatum I M N} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {act : Θ →* P.Aut} {A : ToralTwist X.hom ρ act} {δ : ToralDilation k P}
  (E : A.Dilation δ) (D : LineBundle X.left) {B : Over (Spec (.of k))}
  (a : Parameter X (E.twistedBase D) B) {Z : Over X.left}
  (l : LineFrame D Z) (s : ρ.F.obj (op Z))

/-- Evaluation in a line frame and an outer frame over the same test scheme. -/
def splitEvaluation : pullback B.hom (Z.hom ≫ X.hom) ⟶ (toralBase k P).left :=
  pullback.lift (pullback.map B.hom (Z.hom ≫ X.hom) B.hom X.hom (𝟙 _) Z.hom (𝟙 _)
      (by simp) (by simp) ≫ a.left) (pullback.snd B.hom (Z.hom ≫ X.hom)) (by
        rw [Category.assoc, Over.w a]
        exact pullback.lift_snd _ _ _) ≫
    (E.baseIso l s).hom.left ≫ pullback.fst _ _

@[reassoc]
theorem splitEvaluation_over : splitEvaluation X E D a l s ≫ (toralBase k P).hom =
    pullback.snd B.hom (Z.hom ≫ X.hom) ≫ Z.hom ≫ X.hom := by
  have h : (E.baseIso l s).hom.left ≫ pullback.snd _ _ = pullback.snd _ _ :=
    Over.w (E.baseIso l s).hom
  rw [splitEvaluation, Category.assoc, Category.assoc, pullback.condition,
    ← Category.assoc (E.baseIso l s).hom.left, h, ← Category.assoc]
  exact congrArg (· ≫ Z.hom ≫ X.hom) (pullback.lift_snd _ _ _)

private theorem splitCover_square : IsPullback
    ((Over.pullback Z.hom).map (E.twistedCover D)).left
    ((E.spaceIso l s).hom.left ≫ pullback.fst _ _)
    ((E.baseIso l s).hom.left ≫ pullback.fst _ _) (toralCover k P).left := by
  have sq : IsPullback ((Over.pullback Z.hom).map (E.twistedCover D)).left
      (E.spaceIso l s).hom.left (E.baseIso l s).hom.left
      ((Over.pullback (Z.hom ≫ X.hom)).map (toralCover k P)).left := by
    apply IsPullback.of_vert_isIso
    exact ⟨congrArg CommaMorphism.left (E.baseIso_cover l s)⟩
  exact sq.paste_vert (RelativeLevi.isPullback_over_baseChange (Z.hom ≫ X.hom) _)

/-- On the split cameral family, the map to the twisted family pulls back
the chart along the projection to the curve. -/
theorem splitCameral_chart :
    let Y := cameralCover X (E.twistedCover D) a
    let q := pullback.snd (toralCover k P).left (splitEvaluation X E D a l s)
    ∃ i : pullback (toralCover k P).left (splitEvaluation X E D a l s) ⟶ Y.left,
      IsPullback i (q ≫ pullback.snd _ _) (Y.hom ≫ (family X B).hom) Z.hom ∧
      i ≫ cameralProjection X (E.twistedCover D) a = q ≫ pullback.fst _ _ := by
  let r := pullback.map B.hom (Z.hom ≫ X.hom) B.hom X.hom (𝟙 _) Z.hom (𝟙 _)
    (by simp) (by simp)
  have hr : r ≫ (family X B).hom = pullback.snd _ _ ≫ Z.hom := pullback.lift_snd _ _ _
  have hr' : r ≫ projection X B = pullback.fst _ _ :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hp : IsPullback r (pullback.snd _ _) (family X B).hom Z.hom := by
    refine IsPullback.of_right ?_ hr (IsPullback.of_hasPullback B.hom X.hom)
    rw [show r ≫ pullback.fst B.hom X.hom = _ from hr']
    exact IsPullback.of_hasPullback B.hom (Z.hom ≫ X.hom)
  let b := pullback.lift (r ≫ a.left) (pullback.snd B.hom (Z.hom ≫ X.hom))
    (show (r ≫ a.left) ≫ (E.twistedBase D).hom = _ by rw [Category.assoc, Over.w a, hr])
  let q := pullback.snd (toralCover k P).left (splitEvaluation X E D a l s)
  have h : IsPullback q (pullback.fst _ _) (b ≫ (E.baseIso l s).hom.left ≫ pullback.fst _ _)
      (toralCover k P).left := (IsPullback.of_hasPullback _ _).flip
  have h' := (h.of_bot' (splitCover_square X E D l s)).paste_vert
    (RelativeLevi.isPullback_over_baseChange Z.hom (E.twistedCover D))
  rw [show b ≫ pullback.fst (E.twistedBase D).hom Z.hom = r ≫ a.left from
    pullback.lift_fst _ _ _] at h'
  have hc := h'.of_bot' (cameral_isPullback X (E.twistedCover D) a).flip
  refine ⟨_, hc.flip.paste_vert hp, ?_⟩
  rw [cameralProjection, ← Category.assoc, hc.w.symm, Category.assoc, hr']

set_option backward.isDefEq.respectTransparency false in
private theorem smoothLocus_of_smooth_chart {U Y S : Scheme.{u}} (i : U ⟶ Y) (p : Y ⟶ S)
    [Smooth i] [LocallyOfFinitePresentation p] [IsLocallyNoetherian Y] (x : U)
    (hx : x ∈ (i ≫ p).smoothLocus) : i x ∈ p.smoothLocus := by
  let W := (i ≫ p).smoothLocus
  let V : Y.Opens := ⟨i '' W, i.isOpenMap _ W.2⟩
  have hWV : W ≤ i ⁻¹ᵁ V := fun w hw => ⟨w, hw, rfl⟩
  let q := i.resLE V W hWV
  have : Smooth q := IsZariskiLocalAtSource.resLE hWV inferInstance
  have : Surjective q := by
    constructor
    rintro ⟨_, w, hw, rfl⟩
    refine ⟨⟨w, hw⟩, V.ι.isOpenEmbedding.injective ?_⟩
    change (q ≫ V.ι) ⟨w, hw⟩ = _
    rw [Scheme.Hom.resLE_comp_ι]
    rfl
  have : Smooth (q ≫ V.ι ≫ p) := by
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      ← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact Scheme.Opens.ι_preimage_self W
  have : Smooth (V.ι ≫ p) :=
    ReducedBaseSmooth.smooth_of_smooth_comp_of_surjective q (V.ι ≫ p)
  have h : V.ι ⁻¹ᵁ p.smoothLocus = ⊤ := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  exact show (⟨i x, x, hx, rfl⟩ : V) ∈ V.ι ⁻¹ᵁ p.smoothLocus from h ▸ trivial

set_option backward.isDefEq.respectTransparency false in
/-- Every point of the curve lifts to an étale chart with both frames. -/
theorem exists_split_chart (x : X.left) :
    ∃ (Z : Over X.left), Etale Z.hom ∧ Nonempty (LineFrame D Z) ∧
      Nonempty (ρ.F.obj (op Z)) ∧ x ∈ Set.range Z.hom := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
  obtain ⟨Z, f, hf, hl, z, hz⟩ := exists_framed_neighborhood D (Over.mk (𝒰.f i)) y
  have h : f.left ≫ 𝒰.f i = Z.hom := Over.w f
  have : Etale (𝒰.f i) := 𝒰.map_prop i
  refine ⟨Z, ?_, hl, (h𝒰 i).map (ρ.F.map f.op), z, ?_⟩
  · rw [← h]
    infer_instance
  · rw [← h, Scheme.Hom.comp_apply, hz]
    exact hy

variable [Smooth X.hom] [IsProper X.hom] [IsLocallyNoetherian B.left]
  [IsFinite (E.twistedCover D).left] [IsFinite (toralCover k P).left]

/-- A parameter is in the smooth cameral open if all the projections
in split étale charts are smooth at every point over the parameter. -/
theorem mem_smoothCameralOpen_of_split (t : B.left)
    (h : ∀ (Z : Over X.left) [Etale Z.hom] (l : LineFrame D Z) (s : ρ.F.obj (op Z)),
      let p := pullback.snd (toralCover k P).left (splitEvaluation X E D a l s) ≫
        pullback.fst B.hom (Z.hom ≫ X.hom)
      ∀ y, p y = t → y ∈ p.smoothLocus) :
    t ∈ smoothCameralOpen X (E.twistedCover D) a := by
  rw [mem_smoothCameralOpen]
  intro y hy
  let Y := cameralCover X (E.twistedCover D) a
  let p := cameralProjection X (E.twistedCover D) a
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨Z, he, ⟨l⟩, ⟨s⟩, z, hz⟩ :=
    exists_split_chart X D (ρ := ρ) ((Y.hom ≫ (family X B).hom) y)
  obtain ⟨i, hi, hp⟩ := splitCameral_chart X E D a l s
  have : Etale i := MorphismProperty.of_isPullback hi.flip he
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hi y z hz.symm
  rw [← hw]
  apply smoothLocus_of_smooth_chart i p
  change w ∈ (i ≫ cameralProjection X (E.twistedCover D) a).smoothLocus
  rw! [hp]
  apply h Z l s w
  rw [← hp, Scheme.Hom.comp_apply, hw, hy]

end Langlands.Ngo.Hitchin
