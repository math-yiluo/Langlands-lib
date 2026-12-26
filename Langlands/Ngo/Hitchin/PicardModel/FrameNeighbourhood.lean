import Langlands.Ngo.Hitchin.PicardModel.FrameCoordinates
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! # Étale neighbourhoods realizing a prescribed section along a closed subscheme -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin.FrameCoordinates
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {T D P : Scheme.{u}}

/-- Shrink an étale neighbourhood around a chosen lift of a closed subscheme
so that the lift gives the whole inverse image of the closed subscheme. -/
theorem shrink (d : D ⟶ T) [IsClosedImmersion d] (b : P ⟶ T) [Etale b]
    (l : D ⟶ P) (hl : l ≫ b = d) :
    ∃ O : P.Opens, Set.range l ⊆ O ∧ ∀ ⦃F : Scheme.{u}⦄ (a : F ⟶ O) (c : F ⟶ D),
      a ≫ O.ι ≫ b = c ≫ d → a ≫ O.ι = c ≫ l := by
  let k := pullback.lift (𝟙 D) l (by simp [hl] : 𝟙 D ≫ d = l ≫ b)
  have hf : k ≫ pullback.fst d b = 𝟙 D := pullback.lift_fst ..
  have hs : k ≫ pullback.snd d b = l := pullback.lift_snd ..
  have : MorphismProperty.HasOfPostcompProperty (@IsOpenImmersion.{u}) (@Etale.{u}) :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
      (fun _ _ f (_ : Etale f) ↦ inferInstanceAs (IsOpenImmersion (pullback.diagonal f)))
  have : IsOpenImmersion k := by
    apply MorphismProperty.of_postcomp (W := @IsOpenImmersion) (W' := @Etale)
      k (pullback.fst d b) (inferInstanceAs (Etale _))
    rw [hf]
    infer_instance
  let r := pullback.snd d b
  let O : P.Opens := ⟨(r '' (Set.range k)ᶜ)ᶜ,
    (r.isClosedEmbedding.isClosedMap _ k.isOpenEmbedding.isOpen_range.isClosed_compl).isOpen_compl⟩
  refine ⟨O, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy, e⟩
    apply hy
    refine ⟨x, r.isClosedEmbedding.injective ?_⟩
    exact (show (k ≫ r) x = l x by rw [show k ≫ r = l from hs]).trans e.symm
  · intro F a c e
    let t := pullback.lift c (a ≫ O.ι) (by rw [Category.assoc, e] : c ≫ d = (a ≫ O.ι) ≫ b)
    have ht : t ≫ r = a ≫ O.ι := pullback.lift_snd ..
    have sub : Set.range t ⊆ Set.range k := by
      rintro _ ⟨x, rfl⟩
      by_contra hx
      exact (a x).property ⟨t x, hx, show (t ≫ r) x = (a ≫ O.ι) x by rw [ht]⟩
    let v := IsOpenImmersion.lift k t sub
    have hv : v ≫ k = t := IsOpenImmersion.lift_fac ..
    have hc : v = c := by
      calc
        v = v ≫ k ≫ pullback.fst d b := by rw [hf, Category.comp_id]
        _ = c := by rw [← Category.assoc, hv]; exact pullback.lift_fst ..
    rw [← ht, ← hv, Category.assoc, show k ≫ r = l from hs, hc]

variable {X Y Z : Scheme.{u}}

/-- Over each point of the closed mark there is an étale neighbourhood
with a section agreeing with the prescribed one on all marked tests. -/
theorem extend_at (z : Z ⟶ X) [IsClosedImmersion z] (f : Y ⟶ X) [Smooth f]
    (m : Z ⟶ Y) (hm : m ≫ f = z) (x : Z) :
    ∃ (W : Scheme.{u}) (w : W ⟶ X) (p : W ⟶ Y),
      Etale w ∧ z x ∈ Set.range w ∧ p ≫ f = w ∧
      ∀ ⦃F : Scheme.{u}⦄ (a : F ⟶ W) (c : F ⟶ Z), a ≫ w = c ≫ z → a ≫ p = c ≫ m := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := Smooth.exists_isStandardSmooth f (m x)
  let B : X.Opens := ⟨(z '' (m ⁻¹' (V : Set Y))ᶜ)ᶜ,
    (z.isClosedEmbedding.isClosedMap _ (V.isOpen.preimage m.continuous).isClosed_compl).isOpen_compl⟩
  have hxB : z x ∈ B := by
    rintro ⟨y, hy, eq⟩
    exact hy (by rw [z.isClosedEmbedding.injective eq]; exact hx)
  have hxU : z x ∈ U := by rw [← hm]; exact e hx
  obtain ⟨T, hT, hxT, hTU⟩ := exists_isAffineOpen_mem_and_subset
    (show z x ∈ U ⊓ B from ⟨hxU, hxB⟩)
  have : IsAffine T := hT
  let d := pullback.snd z T.ι
  let r := pullback.fst z T.ι
  have hr : r ≫ z = d ≫ T.ι := pullback.condition
  have hj : Set.range T.ι ⊆ Set.range hU.fromSpec := by
    rw [Scheme.Opens.range_ι, hU.range_fromSpec]
    exact fun _ hy ↦ (hTU hy).1
  have ha : Set.range (r ≫ m) ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    by_contra hy
    exact (hTU (d y).property).2 ⟨r y, hy, show (r ≫ z) y = (d ≫ T.ι) y by rw [hr]⟩
  let j := IsOpenImmersion.lift hU.fromSpec T.ι hj
  let a := IsOpenImmersion.lift hV.fromSpec (r ≫ m) ha
  have hj' : j ≫ hU.fromSpec = T.ι := IsOpenImmersion.lift_fac ..
  have ha' : a ≫ hV.fromSpec = r ≫ m := IsOpenImmersion.lift_fac ..
  have he : a ≫ Spec.map (f.appLE U V e) = d ≫ j := by
    rw [← cancel_mono hU.fromSpec, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e,
      ← Category.assoc, ha', Category.assoc, hm, hr, Category.assoc, hj']
  obtain ⟨P, b, p, l, hb, hp, hl, hlp⟩ := extend_standard d j a _ hf he
  obtain ⟨O, hO, ho⟩ := shrink d b l hl
  refine ⟨O, O.ι ≫ b ≫ T.ι, O.ι ≫ p ≫ hV.fromSpec, inferInstance, ?_, ?_, ?_⟩
  · obtain ⟨y, _, hy⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := z) (g := T.ι) x ⟨z x, hxT⟩ rfl
    refine ⟨⟨l y, hO ⟨y, rfl⟩⟩, ?_⟩
    change T.ι ((l ≫ b) y) = z x
    rw [hl, show d y = _ from hy]
    rfl
  · rw [Category.assoc, Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e,
      ← Category.assoc p, hp, Category.assoc b, hj']
  · intro F s c h
    let t := pullback.lift c (s ≫ O.ι ≫ b)
      (by simp only [Category.assoc]; exact h.symm : c ≫ z = (s ≫ O.ι ≫ b) ≫ T.ι)
    have ht : t ≫ d = s ≫ O.ι ≫ b := pullback.lift_snd ..
    have ht' : t ≫ r = c := pullback.lift_fst ..
    rw [← Category.assoc, ho s t ht.symm, Category.assoc, ← Category.assoc l, hlp,
      ha', ← Category.assoc, ht']

/-- A smooth surjection has a section on a smooth surjective cover realizing a
prescribed section on the entire pullback of a closed subscheme. -/
theorem extend_cover (z : Z ⟶ X) [IsClosedImmersion z] (f : Y ⟶ X) [Smooth f]
    [Surjective f] (m : Z ⟶ Y) (hm : m ≫ f = z) :
    ∃ (W : Scheme.{u}) (w : W ⟶ X) (p : W ⟶ Y),
      Smooth w ∧ Surjective w ∧ p ≫ f = w ∧
      ∀ ⦃F : Scheme.{u}⦄ (a : F ⟶ W) (c : F ⟶ Z), a ≫ w = c ≫ z → a ≫ p = c ≫ m := by
  have aux : ∀ x : X, ∃ (W : Scheme.{u}) (w : W ⟶ X) (p : W ⟶ Y),
      Smooth w ∧ x ∈ Set.range w ∧ p ≫ f = w ∧
      ∀ ⦃F : Scheme.{u}⦄ (a : F ⟶ W) (c : F ⟶ Z), a ≫ w = c ≫ z → a ≫ p = c ≫ m := by
    intro x
    by_cases hx : x ∈ Set.range z
    · obtain ⟨y, rfl⟩ := hx
      obtain ⟨W, w, p, hw, h, e, t⟩ := extend_at z f m hm y
      exact ⟨W, w, p, inferInstance, h, e, t⟩
    · let V : X.Opens := ⟨(Set.range z)ᶜ, z.isClosedEmbedding.isClosed_range.isOpen_compl⟩
      let U := f ⁻¹ᵁ V
      refine ⟨U, U.ι ≫ f, U.ι, inferInstance, ?_, rfl, ?_⟩
      · obtain ⟨y, hy⟩ := f.surjective x
        exact ⟨⟨y, show f y ∈ V by rw [hy]; exact hx⟩, hy⟩
      · intro F a c h
        have : IsEmpty F := ⟨fun y ↦ (a y).property
          ⟨c y, show (c ≫ z) y = (a ≫ U.ι ≫ f) y by rw [h]⟩⟩
        exact isInitialOfIsEmpty.hom_ext _ _
  choose W w p hw hx he ht using aux
  refine ⟨∐ W, Sigma.desc w, Sigma.desc p,
    IsZariskiLocalAtSource.sigmaDesc (P := @Smooth) hw,
    Surjective.sigmaDesc_of_union_range_eq_univ ?_, ?_, ?_⟩
  · exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩
  · exact Sigma.hom_ext _ _ fun x ↦ by simp [he]
  · intro F a c e
    refine Scheme.Cover.hom_ext ((sigmaOpenCover W).pullback₁ a) _ _ fun x ↦ ?_
    change pullback.fst a (Sigma.ι W x) ≫ a ≫ Sigma.desc p =
      pullback.fst a (Sigma.ι W x) ≫ c ≫ m
    rw [pullback.condition_assoc, Sigma.ι_comp_desc, ← Category.assoc _ c]
    apply ht
    rw [Category.assoc, ← e, pullback.condition_assoc, Sigma.ι_comp_desc]

end Langlands.Ngo.Hitchin.FrameCoordinates
