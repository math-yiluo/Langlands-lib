import Langlands.Ngo.Hitchin.NeutralReduction

/-! # Finite étale covers for simultaneous choices -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin.Neutral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S Y : Scheme.{u}}

/-- Nonempty clopens meet a fixed fibre. Thus each nontrivial splitting
strictly reduces the number of points above that fibre on both sides. -/
private theorem partition [ConnectedSpace S] (p : Y ⟶ S) [IsFinite p] [Etale p]
    (s : S) (U : Set Y) (hU : IsClopen U) (hn : U.Nonempty) :
    ∃ (I : Type u) (_ : Finite I) (_ : Nonempty I) (V : I → Set Y),
      (∀ i, IsClopen (V i) ∧ _root_.IsConnected (V i)) ∧ ∀ y ∈ U, ∃ i, y ∈ V i := by
  let F : Set Y := p ⁻¹' {s}
  have hit (A : Set Y) (ha : IsClopen A) (ne : A.Nonempty) : (A ∩ F).Nonempty := by
    have hc : IsClopen (p '' A) := ⟨p.isClosedMap A ha.1, p.isOpenMap A ha.2⟩
    obtain ⟨y, hy, he⟩ := (show s ∈ p '' A by rw [hc.eq_univ (ne.image _)]; trivial)
    exact ⟨y, hy, he⟩
  induction hncard : (U ∩ F).ncard using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases h : _root_.IsPreconnected U
    · exact ⟨PUnit, inferInstance, inferInstance, fun _ => U, fun _ => ⟨hU, hn, h⟩,
        fun _ hy => ⟨PUnit.unit, hy⟩⟩
    obtain ⟨A, B, ha, hb, na, nb, hd, rfl⟩ := hU.not_isPreconnected_iff.mp h
    have fin := (p.finite_preimage_singleton s).subset (Set.inter_subset_right (s := A ∪ B))
    have ia : (A ∩ F).ncard < n := by
      rw [← hncard]
      apply Set.ncard_lt_ncard _ fin
      obtain ⟨b, hb', hf⟩ := hit B hb nb
      exact ⟨Set.inter_subset_inter_left _ Set.subset_union_left,
        fun h => Set.disjoint_left.mp hd (h ⟨Or.inr hb', hf⟩).1 hb'⟩
    have ib : (B ∩ F).ncard < n := by
      rw [← hncard]
      apply Set.ncard_lt_ncard _ fin
      obtain ⟨a, ha', hf⟩ := hit A ha na
      exact ⟨Set.inter_subset_inter_left _ Set.subset_union_right,
        fun h => Set.disjoint_left.mp hd ha' (h ⟨Or.inl ha', hf⟩).1⟩
    obtain ⟨I, _, _, V, hv, cv⟩ := ih _ ia A ha na rfl
    obtain ⟨J, _, _, W, hw, cw⟩ := ih _ ib B hb nb rfl
    refine ⟨I ⊕ J, inferInstance, inferInstance, Sum.elim V W, ?_, ?_⟩
    · exact fun i => by cases i with | inl a => exact hv a | inr b => exact hw b
    · rintro y (h|h)
      · obtain ⟨i, hi⟩ := cv y h
        exact ⟨Sum.inl i, hi⟩
      · obtain ⟨j, hj⟩ := cw y h
        exact ⟨Sum.inr j, hj⟩

private theorem simultaneous {I : Type u} [Finite I] (E : I → Over S)
    (hf : ∀ i, IsFinite (E i).hom) (he : ∀ i, Etale (E i).hom)
    (hs : ∀ i, Surjective (E i).hom) :
    ∃ (D : Over S) (d : ∀ i, D ⟶ E i), IsFinite D.hom ∧ Etale D.hom ∧ Surjective D.hom ∧
      ∀ (T : Over S) (e : ∀ i, T ⟶ E i), ∃ t : T ⟶ D, ∀ i, t ≫ d i = e i := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨D, d, f, g, h, hd⟩ := ih (E ∘ e) (fun i => hf _) (fun i => he _) (fun i => hs _)
    refine ⟨D, fun i => d (e.symm i) ≫ eqToHom (congrArg E (e.apply_symm_apply i)), f, g, h, ?_⟩
    intro T a
    obtain ⟨t, ht⟩ := hd T (fun i => a (e i))
    refine ⟨t, fun i => ?_⟩
    rw [← Category.assoc, ht]
    exact (show ∀ j (h : j = i), a j ≫ eqToHom (congrArg E h) = a i from
      fun j h => by subst j; simp) _ (e.apply_symm_apply i)
  | h_empty =>
    refine ⟨Over.mk (𝟙 S), fun i => i.elim, ?_, ?_, ?_, fun T _ =>
      ⟨Over.homMk T.hom (by simp), fun i => i.elim⟩⟩ <;> dsimp <;> infer_instance
  | h_option ih =>
    obtain ⟨D, d, f, g, h, hd⟩ := ih (E ∘ some) (fun i => hf _) (fun i => he _) (fun i => hs _)
    have := hf none
    have := he none
    have := hs none
    let A : Over S := Over.mk (pullback.snd (E none).hom D.hom ≫ D.hom)
    let b : A ⟶ D := Over.homMk (pullback.snd _ _)
    let a : A ⟶ E none := Over.homMk (pullback.fst _ _) pullback.condition
    refine ⟨A, (fun i => by cases i with | none => exact a | some j => exact b ≫ d j),
      ?_, ?_, ?_, ?_⟩
    · dsimp [A]; infer_instance
    · dsimp [A]; infer_instance
    · dsimp [A]; infer_instance
    intro T u
    obtain ⟨t, ht⟩ := hd T (fun i => u (some i))
    let l := pullback.lift (u none).left t.left ((Over.w _).trans (Over.w _).symm)
    let r : T ⟶ A := Over.homMk l (by simp [l, A])
    have hr : r ≫ b = t := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
    refine ⟨r, ?_⟩
    rintro (_|j)
    · exact Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    · change r ≫ b ≫ d j = _
      rw [← Category.assoc, hr, ht]

/-- Simultaneously realize all choices over spectra of fields. -/
structure Choices {I : Type u} (E : I → Over S) where
  J : Type u
  fin : Finite J
  ne : Nonempty J
  D : J → Over S
  d : ∀ j i, D j ⟶ E i
  finite : ∀ j, IsFinite (D j).hom
  etale : ∀ j, Etale (D j).hom
  sur : ∀ j, Surjective (D j).hom
  conn : ConnectedSpace S → ∀ j, ConnectedSpace (D j).left
  all : ∀ (T : Over S) [Subsingleton T.left] [Nonempty T.left] (e : ∀ i, T ⟶ E i),
    ∃ (j : J) (t : T ⟶ D j), ∀ i, t ≫ d j i = e i

theorem choices {I : Type u} [Finite I] (E : I → Over S)
    (hf : ∀ i, IsFinite (E i).hom) (he : ∀ i, Etale (E i).hom)
    (hs : ∀ i, Surjective (E i).hom) : Nonempty (Choices E) := by
  obtain ⟨D, d, f, g, h, hd⟩ := simultaneous E hf he hs
  by_cases hc : ConnectedSpace S
  · let s : S := Classical.arbitrary _
    obtain ⟨y, hy⟩ := D.hom.surjective s
    obtain ⟨J, fi, ne, V, hv, cv⟩ := partition D.hom s Set.univ isClopen_univ ⟨y, trivial⟩
    let U : J → D.left.Opens := fun j => ⟨V j, (hv j).1.isOpen⟩
    let A (j : J) : Over S := Over.mk ((U j).ι ≫ D.hom)
    let b (j : J) : A j ⟶ D := Over.homMk (U j).ι
    have cl (j : J) : IsClosedImmersion (U j).ι := IsClosedImmersion.of_isPreimmersion _ (by
      rw [Scheme.Opens.range_ι]; exact (hv j).1.isClosed)
    refine ⟨J, fi, ne, A, fun j i => b j ≫ d i, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; have := cl j; dsimp [A]; infer_instance
    · intro j; dsimp [A]; infer_instance
    · intro j
      have := cl j
      let p := (U j).ι ≫ D.hom
      have hp : IsClopen (Set.range p) := ⟨p.isClosedMap.isClosed_range, p.isOpenMap.isOpen_range⟩
      obtain ⟨z, hz⟩ := (hv j).2.nonempty
      exact ⟨Set.range_eq_univ.mp (hp.eq_univ ⟨_, ⟨z, hz⟩, rfl⟩)⟩
    · exact fun _ j => isConnected_iff_connectedSpace.mp (hv j).2
    · intro T hT hne e
      obtain ⟨t, ht⟩ := hd T e
      obtain ⟨z⟩ := hne
      obtain ⟨j, hj⟩ := cv (t.left z) trivial
      have hr : Set.range t.left ⊆ Set.range (b j).left := by
        change _ ⊆ Set.range (U j).ι
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨w, rfl⟩
        rw [Subsingleton.elim w z]
        exact hj
      have : IsOpenImmersion (b j).left := inferInstanceAs (IsOpenImmersion (U j).ι)
      refine ⟨j, Langlands.GroupScheme.FiniteEtaleImage.liftOver (b j) t hr, fun i => ?_⟩
      rw [← Category.assoc, Langlands.GroupScheme.FiniteEtaleImage.liftOver_fac, ht]
  · refine ⟨PUnit, inferInstance, inferInstance, fun _ => D, fun _ => d, fun _ => f,
      fun _ => g, fun _ => h, fun c => (hc c).elim, ?_⟩
    intro T _ _ e
    obtain ⟨t, ht⟩ := hd T e
    exact ⟨PUnit.unit, t, ht⟩

end Langlands.Ngo.Hitchin.Neutral
