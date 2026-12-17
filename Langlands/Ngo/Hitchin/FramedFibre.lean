import Langlands.Ngo.Hitchin.Delta
import Langlands.Ngo.Hitchin.SplitCameralPairProof

/-! # Frame and toral coordinates on a split cameral fibre -/

noncomputable section
universe u v w
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Langlands.AlgebraicGeometry
open Langlands.GroupScheme SemidirectProduct
open CategoryTheory.MonoidalCategory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Ngo.Hitchin.FramedFibre
open SplitCameralPairProof

variable {B : Scheme.{u}} (X : Over B) {V : Over B} {T C R : Over X.left}
    {H : GroupScheme X.left} (σ : SchemeAction H T) (π : T ⟶ C)
    {W : Type v} [Group W] {Θ : Type w} [Group Θ] {φ : Θ →* MulAut W}
    (F : DeckSections R H φ)

/-- A deck translation on the splitting cover over a field extension. -/
abbrev translation (V : Over B) (θ : Θ) :=
  ((Over.pullback (family X V).hom).map (F.deck θ).asIso.hom).left

lemma translation_frame (V : Over B) (θ : Θ) :
    translation X F V θ ≫ pullback.fst R.hom (family X V).hom =
      pullback.fst R.hom (family X V).hom ≫ (F.deck θ).asIso.hom.left := by
  simp [translation]

lemma translation_base (V : Over B) (θ : Θ) :
    translation X F V θ ≫ (splittingCover X R V).hom = (splittingCover X R V).hom :=
  Over.w _

lemma translation_one (V : Over B) : translation X F V 1 = 𝟙 _ := by
  rw [translation, map_one]
  change ((Over.pullback (family X V).hom).map (𝟙 R)).left = _
  rw [CategoryTheory.Functor.map_id]
  rfl

instance (V : Over B) (θ : Θ) : IsIso (translation X F V θ) :=
  inferInstanceAs (IsIso ((Over.forget _).map ((Over.pullback (family X V).hom).map
    (F.deck θ).asIso.hom)))

/-- The two coordinates needed to restrict a split cameral fibre to a framed
disc, including the deck and Weyl translations on them. -/
structure Coordinates (a : Parameter X C V) {Y : Scheme.{u}} (q : Y ⟶ V.left)
    (ρ : W ⋊[φ] Θ →* Aut Y) (y : Y ⟶ (splittingCover X R V).left) (t : Y ⟶ T.left) : Prop where
  square : IsPullback t y π.left ((splittingCover X R V).hom ≫ a.left)
  over_base : y ≫ (splittingCover X R V).hom ≫ projection X V = q
  translate (g : W ⋊[φ] Θ) : (ρ g).asIso.hom ≫ y = y ≫ translation X F V g.right
  weyl (w : W) : ∃ l : Y ⟶ (H.X ⊗ T).left,
    l ≫ pullback.fst H.X.hom T.hom =
      y ≫ pullback.fst R.hom (family X V).hom ≫ (F.coord w).left ∧
    l ≫ pullback.snd H.X.hom T.hom = t ∧
    (ρ (inl w)).asIso.hom ≫ t = l ≫ σ.hom.left

variable (hπ : σ.IsInvariant π)

private lemma action_snd (a : Parameter X C V) (g : W ⋊[φ] Θ) :
    (splitCameralAction X a π F σ hπ g).asIso.hom.left ≫ splitCameralSnd X R π a =
      splitCameralSnd X R π a ≫ translation X F V g.right := by
  exact congrArg (fun f => f.left)
    ((F.pullback (family X V).hom).transform_snd (cameralAction X a σ π hπ) g)

/-- Transport the two projections from a cameral cover at a single parameter
along an equivariant isomorphism. -/
private lemma coordinates_of_iso (a : Parameter X C V) {Y : Scheme.{u}} (q : Y ⟶ V.left)
    (ρ : W ⋊[φ] Θ →* Aut Y) (j : Y ⟶ (splitCameralCover X R π a).left) [IsIso j]
    (hj : j ≫ param X R π a = q)
    (he : ∀ g, (ρ g).asIso.hom ≫ j = j ≫ (splitCameralAction X a π F σ hπ g).asIso.hom.left) :
    Coordinates X σ π F a q ρ (j ≫ splitCameralSnd X R π a) (j ≫ toral X R π a) := by
  let c := splitCameralSnd X R π a
  have hc := (splitCameral_isPullback X R π a).paste_horiz (cameral_isPullback X π a)
  constructor
  · have h : IsPullback j (j ≫ c) c (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
    simpa only [Category.id_comp] using h.paste_horiz hc
  · have hp : param X R π a = c ≫ (splittingCover X R V).hom ≫ projection X V := by
      rw [← Category.assoc, ← (splitCameral_isPullback X R π a).w]
      rfl
    rw [Category.assoc, ← hp, hj]
  · intro g
    rw [← Category.assoc, he, Category.assoc, action_snd, Category.assoc]
  · intro w
    obtain ⟨l, h₁, h₂, h₃⟩ := act_toral X π F σ hπ a (inl w)
    refine ⟨j ≫ l, ?_, by rw [Category.assoc, h₂], ?_⟩
    · change l ≫ _ = frame X R π a ≫ (F.deck 1).asIso.hom.left ≫ (F.coord w).left at h₁
      rw [map_one] at h₁
      change l ≫ _ = frame X R π a ≫ 𝟙 _ ≫ (F.coord w).left at h₁
      rw [Category.id_comp] at h₁
      rw [Category.assoc, h₁, frame, Category.assoc, Category.assoc]
    · rw [← Category.assoc, he, Category.assoc, h₃, Category.assoc]

variable {K : Type u} [Field K] {A : Over B}

/-- A geometric fibre has frame and toral coordinates for the corresponding
specialized parameter. -/
theorem coordinates [Smooth X.hom] (rs : C.left.Opens) (a : Parameter X C A)
    (b : Spec (.of K) ⟶ (regularBase X rs a).left) :
    let U := regularBase X rs a
    let z : Over.mk (b ≫ U.hom) ⟶ U := Over.homMk b rfl
    let c := (Over.pullback X.hom).map z ≫ regularParameter X rs a
    let f := (splitCameralFamily X rs a π R).hom
    let τ := splitCameralFamilyAction X rs a σ π hπ R F
    ∃ y t, Coordinates X σ π F c (pullback.snd f b) (fibreAction f τ K b) y t := by
  intro U z c f τ
  obtain ⟨j, ht, hr, h⟩ := change_parameter X R π (regularParameter X rs a) z
  let i : (splitCameralCover X R π c).left ≅ pullback f b := h.isoPullback
  have hi : i.hom ≫ pullback.fst f b = j := h.isoPullback_hom_fst
  have hi' : i.hom ≫ pullback.snd f b = param X R π c := h.isoPullback_hom_snd
  refine ⟨_, _, coordinates_of_iso X σ π F hπ c _ _ i.inv
    ((Iso.inv_comp_eq i).mpr hi'.symm) ?_⟩
  intro g
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  apply pullback.hom_ext
  · rw [Category.assoc, fibreAction_fst, ← Category.assoc, hi, Category.assoc, hi]
    exact (equivariant X π F σ hπ (regularParameter X rs a) g c j b h.w ht hr).symm
  · rw [Category.assoc, fibreAction_hom, hi', Category.assoc, hi', act_param]

end Langlands.Ngo.Hitchin.FramedFibre
