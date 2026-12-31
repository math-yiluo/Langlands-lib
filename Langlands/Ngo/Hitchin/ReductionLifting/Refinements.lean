import Langlands.Ngo.Hitchin.ReductionLifting.Union

/-! # Refinements supported on open subsets -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin.ReductionLifting

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {S : Scheme.{u}} {U V V' Y Z T B : Over S} {J K : GroupScheme S}
  {D : Param.{u}} {s : Y.left ⟶ Spec D.C} {i : J ⟶ K} {a : U ⟶ Y} {f : V ⟶ U} {g : V' ⟶ U}

lemma left_pb (p : V ⟶ Y) (q : V' ⟶ Y) : IsPullback (pullback.fst p q).left
    (pullback.snd p q).left p.left q.left := (IsPullback.of_hasPullback p q).map (Over.forget S)

lemma affine_pb (p : V ⟶ Y) (q : V' ⟶ Y) [IsAffine V.left] [IsAffine V'.left]
    [Y.left.IsSeparated] : IsAffine (pullback p q).left := by
  have : IsAffineHom q.left := IsAffineHom.of_comp q.left (terminal.from Y.left)
  exact IsAffine.of_isPullback (left_pb p q)

lemma pb_range (p : V ⟶ Y) (q : V' ⟶ Y) :
    Set.range (pullback.fst p q ≫ p).left = Set.range p.left ∩ Set.range q.left := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨(pullback.fst p q).left z, rfl⟩, (by rw [pullback.condition]; exact ⟨_, rfl⟩)⟩
  · rintro ⟨⟨u, rfl⟩, ⟨v, h⟩⟩
    obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback (left_pb p q) u v h.symm
    exact ⟨z, congrArg p.left hz⟩

abbrev part (Y : Over S) (A : Y.left.Opens) := Over.mk (A.ι ≫ Y.hom)

abbrev into (Y : Over S) (A : Y.left.Opens) : part Y A ⟶ Y := Over.homMk A.ι rfl

instance (Y : Over S) (A : Y.left.Opens) : Mono (into Y A) := by
  apply (Over.forget S).mono_of_mono_map
  exact inferInstanceAs (Mono A.ι)

lemma range_into (Y : Over S) (A : Y.left.Opens) : Set.range (into Y A).left = A :=
  Scheme.Opens.range_ι _

lemma map_to_part (p : T ⟶ Y) [Flat p.left] (A : Y.left.Opens) (h : Set.range p.left = A) :
    ∃ b : T ⟶ part Y A, p = b ≫ into Y A ∧ Flat b.left ∧ Surjective b.left := by
  have hs : Set.range p.left ⊆ Set.range A.ι := by rw [Scheme.Opens.range_ι, h]
  let b₀ := IsOpenImmersion.lift A.ι p.left hs
  have hb : b₀ ≫ A.ι = p.left := IsOpenImmersion.lift_fac _ _ _
  let b : T ⟶ part Y A := Over.homMk b₀ (by
    change b₀ ≫ A.ι ≫ Y.hom = _
    rw [← Category.assoc, hb, Over.w])
  refine ⟨b, Over.OverMorphism.ext hb.symm,
    MorphismProperty.of_isPullback (IsOpenImmersion.isPullback_lift_id _ _ hs).flip ‹Flat p.left›, ?_⟩
  refine ⟨fun y => ?_⟩
  obtain ⟨z, hz⟩ : A.ι y ∈ Set.range p.left := by rw [h]; exact y.2
  exact ⟨z, A.ι.isOpenEmbedding.injective ((congrArg (fun k => k z) hb).trans hz)⟩

namespace Problem

/-- A corrected transition on an affine refinement whose image is the specified open. -/
def On (L : Problem D s i a) (A : Y.left.Opens) : Prop :=
  ∃ (V : Over S) (f : V ⟶ U), IsAffine V.left ∧ Flat (f ≫ a).left ∧
    LocallyOfFinitePresentation (f ≫ a).left ∧ Set.range (f ≫ a).left = A ∧ ∃ r, L.Solves f r

variable (L : Problem D s i a) [Y.left.IsSeparated] [Smooth J.X.hom] [Smooth K.X.hom]

lemma on_affine [IsAffine U.left] [Flat a.left] [LocallyOfFinitePresentation a.left]
    [Surjective a.left] {A : Y.left.Opens} (hA : IsAffineOpen A) : L.On A := by
  let j := into Y A
  let f := pullback.fst a j
  let b := pullback.snd a j
  have : IsAffine (part Y A).left := hA
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion A.ι)
  have : Flat b.left := MorphismProperty.of_isPullback (left_pb a j) ‹Flat a.left›
  have : LocallyOfFinitePresentation b.left :=
    MorphismProperty.of_isPullback (left_pb a j) ‹LocallyOfFinitePresentation a.left›
  have : Surjective b.left := MorphismProperty.of_isPullback (left_pb a j) ‹Surjective a.left›
  have : IsAffine (pullback a j).left := affine_pb a j
  have hb : f ≫ a = b ≫ j := pullback.condition
  refine ⟨_, f, inferInstance, ?_, ?_, ?_, L.affine f b j hb⟩
  · rw [hb, Over.comp_left]; infer_instance
  · rw [hb, Over.comp_left]; infer_instance
  · rw [pb_range, (show Set.range a.left = Set.univ from Set.range_eq_univ.mpr ‹Surjective a.left›.1),
      Set.univ_inter, range_into]

omit [Y.left.IsSeparated] in
private lemma sum_local (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P]
    (k : V.left ⨿ V'.left ⟶ Y.left) (h : P (coprod.inl ≫ k)) (h' : P (coprod.inr ≫ k)) : P k := by
  apply IsZariskiLocalAtSource.of_openCover (coprodOpenCover.{_, 0} V.left V'.left)
  rintro (u|u)
  · exact h
  · exact h'

omit [Y.left.IsSeparated] [Smooth J.X.hom] [Smooth K.X.hom] in
private lemma sum_on {A A' : Y.left.Opens} [IsAffine V.left] [IsAffine V'.left]
    [Flat (f ≫ a).left] [Flat (g ≫ a).left]
    [LocallyOfFinitePresentation (f ≫ a).left] [LocallyOfFinitePresentation (g ≫ a).left]
    (hf : Set.range (f ≫ a).left = A) (hg : Set.range (g ≫ a).left = A')
    {r : Transition (f ≫ a) J} {r' : Transition (g ≫ a) J}
    (hr : L.Solves f r) (hr' : L.Solves g r') (x : Bridge L r r') : L.On (A ⊔ A') := by
  let d₀ := coprod.desc f.left g.left
  let B := Over.mk (d₀ ≫ U.hom)
  let d : B ⟶ U := Over.homMk d₀ rfl
  have hl : coprod.inl ≫ d₀ = f.left := coprod.inl_desc _ _
  have hm : coprod.inr ≫ d₀ = g.left := coprod.inr_desc _ _
  let l : V ⟶ B := Over.homMk coprod.inl (by
    change coprod.inl ≫ d₀ ≫ U.hom = _
    rw [← Category.assoc, hl, Over.w])
  let m : V' ⟶ B := Over.homMk coprod.inr (by
    change coprod.inr ≫ d₀ ≫ U.hom = _
    rw [← Category.assoc, hm, Over.w])
  have cov (z : B.left) : z ∈ Set.range l.left ∨ z ∈ Set.range m.left := by
    obtain ⟨u|v, e⟩ := (coprodMk V.left V'.left).surjective z
    · exact .inl ⟨u, (coprodMk_inl _ _ _).symm.trans e⟩
    · exact .inr ⟨v, (coprodMk_inr _ _ _).symm.trans e⟩
  let P : Partition f g d := ⟨l, m, Over.OverMorphism.ext hl, Over.OverMorphism.ext hm,
    inferInstanceAs (IsOpenImmersion (coprod.inl : V.left ⟶ V.left ⨿ V'.left)),
    inferInstanceAs (IsOpenImmersion (coprod.inr : V'.left ⟶ V.left ⨿ V'.left)),
    inl_ne_inr _ _, cov⟩
  have hl' : l.left ≫ (d ≫ a).left = (f ≫ a).left := by
    rw [← Over.comp_left, ← Category.assoc, P.hl]
  have hm' : m.left ≫ (d ≫ a).left = (g ≫ a).left := by
    rw [← Over.comp_left, ← Category.assoc, P.hm]
  refine ⟨B, d, inferInstanceAs (IsAffine (V.left ⨿ V'.left)), ?_, ?_, ?_,
    P.solve_union hr hr' x⟩
  · exact sum_local (V := V) (V' := V') (Y := Y) _ _
      (hl'.symm ▸ ‹Flat (f ≫ a).left›) (hm'.symm ▸ ‹Flat (g ≫ a).left›)
  · exact sum_local (V := V) (V' := V') (Y := Y) _ _
      (hl'.symm ▸ ‹LocallyOfFinitePresentation (f ≫ a).left›)
      (hm'.symm ▸ ‹LocallyOfFinitePresentation (g ≫ a).left›)
  · change Set.range _ = (A : Set Y.left) ∪ (A' : Set Y.left)
    rw [← hf, ← hg, ← hl', ← hm']
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      rcases cov z with ⟨u, rfl⟩ | ⟨v, rfl⟩
      · exact .inl ⟨u, rfl⟩
      · exact .inr ⟨v, rfl⟩
    · rintro (⟨u, rfl⟩ | ⟨v, rfl⟩)
      · exact ⟨l.left u, rfl⟩
      · exact ⟨m.left v, rfl⟩

lemma on_union {A A' : Y.left.Opens} (hA : L.On A) (hA' : L.On A')
    (hW : IsAffineOpen (A ⊓ A')) : L.On (A ⊔ A') := by
  obtain ⟨V, f, hv, hfv, hlv, hf, r, hr⟩ := hA
  obtain ⟨V', g, hv', hfv', hlv', hg, r', hr'⟩ := hA'
  let l := pullback.fst (f ≫ a) (g ≫ a)
  let m := pullback.snd (f ≫ a) (g ≫ a)
  have : Flat l.left := MorphismProperty.of_isPullback (left_pb _ _).flip hfv'
  have : Flat (l ≫ f ≫ a).left := by rw [Over.comp_left]; infer_instance
  have : IsAffine (pullback (f ≫ a) (g ≫ a)).left := affine_pb _ _
  have : IsAffine (part Y (A ⊓ A')).left := hW
  obtain ⟨b, hb, hb₁, hb₂⟩ := map_to_part (l ≫ f ≫ a) (A ⊓ A') (by rw [pb_range, hf, hg]; rfl)
  obtain ⟨x⟩ := L.bridge hr hr' b (into Y _) l m (IsPullback.of_hasPullback _ _) hb
  exact L.sum_on hf hg hr hr' x

/-- Global correction when the base is affine over a quasi-compact scheme in which
all open subsets of affine opens are affine. -/
theorem solve [IsAffine U.left] [Flat a.left] [LocallyOfFinitePresentation a.left]
    [Surjective a.left] [IsAffineHom Y.hom] [CompactSpace S]
    (hS : ∀ (A : S.Opens) (A' : S.affineOpens), IsAffineOpen (A ⊓ A'.1)) :
    ∃ (V : Over S) (f : V ⟶ U), IsAffine V.left ∧ Flat (f ≫ a).left ∧
      LocallyOfFinitePresentation (f ≫ a).left ∧ Surjective (f ≫ a).left ∧ ∃ r, L.Solves f r := by
  have h : L.On ⊤ := by
    refine compact_open_induction_on (P := fun A : S.Opens => L.On (Y.hom ⁻¹ᵁ A)) ⊤
      isCompact_univ (L.on_affine (isAffineOpen_bot _)) ?_
    intro A _ A' hA
    exact L.on_union hA (L.on_affine (A'.2.preimage Y.hom)) ((hS A A').preimage Y.hom)
  obtain ⟨V, f, hV, hf, hl, hs, h⟩ := h
  exact ⟨V, f, hV, hf, hl, ⟨Set.range_eq_univ.mp hs⟩, h⟩

end Problem
end Langlands.Ngo.Hitchin.ReductionLifting
