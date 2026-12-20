import Langlands.Endoscopy.TwistedGL.TwistedSubgroupsStatement
import Langlands.Endoscopy.TwistedGL.OrderedWeylProof
import Langlands.Endoscopy.TwistedGL.TwistedWeylProof
import Langlands.Representation.Geometric.StandardIntersectionsProof
import Langlands.Representation.Geometric.ProductLeviSupportCut
import Langlands.Representation.Geometric.FlattenedLevi
import Langlands.Representation.NormalizedIntertwining.WeylIwasawa

/-! # The pinned twist on signed representatives and refined GL subgroups -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining

universe u v
variable {n : ℕ}

private theorem thetaWeyl_rev (w : Equiv.Perm (Fin n)) (j : Fin n) :
    thetaWeyl w j.rev = (w j).rev := by
  change (w j.rev.rev).rev = _
  rw [Fin.rev_rev]

/-- Reversal exchanges inversions starting and ending at a given coordinate. -/
private theorem titsExponent_rev (w : Equiv.Perm (Fin n)) (j : Fin n) :
    titsExponent (thetaWeyl w) j.rev + (w j).val = titsExponent w j + j.val := by
  let s := Finset.univ.filter fun k => k < j
  let t := Finset.univ.filter fun k => w k < w j
  have hs : s.card = j.val := by
    rw [← Fin.card_Iio]
    exact Finset.card_equiv (Equiv.refl _) (by simp [s])
  have ht : t.card = (w j).val := by
    rw [← Fin.card_Iio]
    exact Finset.card_equiv w (by simp [t])
  have h₁ : titsExponent (thetaWeyl w) j.rev + (s ∩ t).card = s.card := by
    refine (congrArg₂ (· + ·) ?_ ?_).trans
      (s.card_filter_add_card_filter_not (fun k => w j < w k))
    · symm
      apply Finset.card_equiv Fin.revPerm
      intro k
      change _ ↔ k.rev ∈ _
      simp [s, thetaWeyl_rev, Fin.rev_lt_rev]
    · congr 1
      ext k
      simp only [s, t, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hk => ⟨fun h => h.not_gt,
        fun h => lt_of_le_of_ne (le_of_not_gt h) (w.injective.ne hk.ne)⟩
  have h₂ : titsExponent w j + (s ∩ t).card = t.card := by
    refine (congrArg₂ (· + ·) ?_ ?_).trans
      (t.card_filter_add_card_filter_not (fun k => j < k))
    · simp only [t, titsExponent, Finset.filter_filter, and_comm]
    · congr 1
      ext k
      simp only [s, t, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [and_comm]
      exact and_congr_right fun hk => ⟨fun h => h.not_gt,
        fun h => lt_of_le_of_ne (le_of_not_gt h) (fun e => hk.ne (congrArg w e))⟩
  omega

section Signed

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {K : Type v} [Field K] [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier)
  (hc : c * c = 1)

private theorem titsLift_entry (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    titsLift F w i j = if w j = i then (-1 : F.Carrier) ^ titsExponent w j else 0 := by
  change ((permutation n F.Carrier w).val *
    Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent w j)) i j = _
  rw [Matrix.mul_diagonal]
  change permutation n F.Carrier w i j * _ = _
  rw [permutation_entry]
  split <;> simp

private theorem inverseTranspose_titsLift (w : Equiv.Perm (Fin n)) :
    inverseTranspose n F.Carrier (titsLift F w) = titsLift F w := by
  rw [titsLift, map_mul, inverseTranspose_permutation]
  congr 1
  apply Units.ext
  exact Matrix.diagonal_transpose _

/-- The antidiagonal signs give the change in the Tits sign after diagram reversal. -/
private theorem glTwist_titsLift (w : Equiv.Perm (Fin n)) :
    glTwist c n hc (titsLift F w) = titsLift F (thetaWeyl w) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  obtain ⟨j, rfl⟩ := Fin.rev_surjective j
  rw [glTwist_entry, Fin.rev_rev, Fin.rev_rev, ← inverseTranspose_entry,
    inverseTranspose_titsLift, titsLift_entry, titsLift_entry, thetaWeyl_rev]
  simp only [Fin.rev_inj]
  split
  · next h =>
    subst i
    have hsign : (w j).rev.val + j.rev.val + titsExponent w j =
        titsExponent (thetaWeyl w) j.rev + (j.rev.val + j.rev.val) := by
      have := titsExponent_rev w j
      rw [Fin.val_rev, Fin.val_rev]
      omega
    rw [map_pow, map_neg, map_one, ← pow_add, ← pow_add, hsign, pow_add,
      pow_add, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  · rw [map_zero, mul_zero]

end Signed

section Standard

variable {E : Type u} [Field E] {K : Type v} [Field K] [Algebra K E]
  (c : E ≃ₐ[K] E) (hc : c * c = 1)

private theorem rev_index (C : BlockShape n) (i : Fin C.length) (a : Fin (C.size i.rev)) :
    (C.reverse.index i a).rev = C.index i.rev a.rev := by
  have h := C.runOffset_reverse_add i.isLt.le
  rw [show C.length - i.val = i.rev.val + 1 by rw [Fin.val_rev]; omega,
    BlockShape.runOffset_succ, BlockShape.runSize, dite_eq_left i.rev.isLt, Fin.eta] at h
  apply Fin.ext
  change (C.reverse.indexEquiv ⟨i, a⟩).rev.val = (C.indexEquiv ⟨i.rev, a.rev⟩).val
  rw [Fin.val_rev, C.reverse.val_indexEquiv_eq i a, C.val_indexEquiv_eq i.rev a.rev, Fin.val_rev a]
  have ha := a.isLt
  omega

private theorem sign_shift (l a b : ℕ) :
    (-1 : E) ^ (l + a) * (-1) ^ (l + b) = (-1) ^ a * (-1) ^ b := by
  rw [pow_add, pow_add, mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- On a diagonal block the two signs from its initial offset cancel. -/
theorem glTwist_leviEmbedding_field (C : BlockShape n) (m : C.Levi E) :
    glTwist c n hc (C.leviEmbedding E m) =
      C.reverse.leviEmbedding E (fun i => glTwist c (C.size i.rev) hc (m i.rev)) := by
  apply Matrix.GeneralLinearGroup.ext
  intro x y
  obtain ⟨⟨i, a⟩, rfl⟩ := C.reverse.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := C.reverse.indexEquiv.surjective y
  change glTwist c n hc (C.leviEmbedding E m) (C.reverse.index i a) (C.reverse.index j b) =
    C.reverse.leviEmbedding E _ (C.reverse.index i a) (C.reverse.index j b)
  rw [glTwist_entry, ← map_inv, rev_index C j b, rev_index C i a]
  by_cases hij : i = j
  · subst j
    erw [C.leviEmbedding_apply_same E _ i.rev b.rev a.rev,
      C.reverse.leviEmbedding_apply_same, glTwist_entry]
    have hval (x : Fin (C.reverse.size i)) : (C.reverse.index i x).val =
        C.reverse.runOffset i + x.val := C.reverse.val_indexEquiv_eq i x
    rw [hval, hval, sign_shift]
    rfl
  · erw [C.leviEmbedding_apply_ne E _ b.rev a.rev (mt Fin.rev_inj.mp (Ne.symm hij)),
      map_zero, mul_zero, C.reverse.leviEmbedding_apply_ne E _ _ _ hij]

private theorem map_reverse (H : BlockShape n → Subgroup (GeneralLinear n E))
    (h : ∀ C g, g ∈ H C → glTwist c n hc g ∈ H C.reverse) (C : BlockShape n) :
    (H C).map (glTwist c n hc).toMonoidHom = H C.reverse := by
  have hrev : C.reverse.reverse = C := by
    cases C
    simp only [BlockShape.reverse, Fin.rev_rev]
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h C x hx
  · intro hg
    exact ⟨glTwist c n hc g, hrev ▸ h C.reverse g hg, glTwist_glTwist c n hc g⟩

private theorem glTwist_mem_parabolic (C : BlockShape n) (g : GeneralLinear n E)
    (hg : g ∈ C.parabolic E) : glTwist c n hc g ∈ C.reverse.parabolic E := by
  apply (C.reverse.mem_parabolic_iff E _).mpr
  intro i j a b hij
  erw [glTwist_entry, rev_index C j b, rev_index C i a,
    (C.mem_parabolic_iff E _).mp ((C.parabolic E).inv_mem hg) j.rev i.rev b.rev a.rev
      (Fin.rev_lt_rev.mpr hij), map_zero, mul_zero]

theorem glTwist_map_parabolic (C : BlockShape n) :
    (C.parabolic E).map (glTwist c n hc).toMonoidHom = C.reverse.parabolic E :=
  map_reverse c hc (fun D => D.parabolic E) (glTwist_mem_parabolic c hc) C

theorem glTwist_map_unipotentSubgroup (C : BlockShape n) :
    (C.unipotentSubgroup E).map (glTwist c n hc).toMonoidHom = C.reverse.unipotentSubgroup E := by
  refine map_reverse c hc (fun D => D.unipotentSubgroup E) ?_ C
  intro D g hg
  refine (D.reverse.mem_unipotentSubgroup_iff E _).mpr
    ⟨glTwist_mem_parabolic c hc D g ((D.mem_unipotentSubgroup_iff E _).mp hg).1, ?_⟩
  intro i a b
  have hd := ((D.mem_unipotentSubgroup_iff E _).mp ((D.unipotentSubgroup E).inv_mem hg)).2
  erw [glTwist_entry, rev_index D i b, rev_index D i a, hd i.rev b.rev a.rev]
  by_cases he : a = b
  · subst b
    erw [ite_eq_left rfl, ite_eq_left rfl, map_one, mul_one, ← mul_pow,
      neg_one_mul, neg_neg, one_pow]
  · erw [ite_eq_right (mt Fin.rev_inj.mp (Ne.symm he)), ite_eq_right he, map_zero, mul_zero]

theorem glTwist_map_leviSubgroup (C : BlockShape n) :
    (C.leviSubgroup E).map (glTwist c n hc).toMonoidHom = C.reverse.leviSubgroup E := by
  refine map_reverse c hc (fun D => D.leviSubgroup E) ?_ C
  rintro D _ ⟨m, rfl⟩
  exact ⟨_, (glTwist_leviEmbedding_field c hc D m).symm⟩

end Standard

section Intersections

/-- In the outer Levi it suffices to impose the radical equations within each
outer block. They say that the entries below the diagonal and those in the
same fine block agree with the identity matrix. -/
private theorem radical_in_levi {E : Type u} [Field E] (B D : BlockShape n)
    (g : GeneralLinear n E) (hg : g ∈ B.leviSubgroup E) :
    g ∈ D.unipotentSubgroup E ↔
      ∀ i j, blockIndex B i = blockIndex B j →
        (j < i ∨ blockIndex D i = blockIndex D j) → g i j = if i = j then 1 else 0 := by
  rw [mem_unipotent_iff_blockIndex, mem_parabolic_iff_blockIndex]
  constructor
  · rintro ⟨hp, hd⟩ i j _ (hlt | he)
    · rcases (blockIndex_monotone D hlt.le).eq_or_lt with he | h
      · exact hd i j he.symm
      · rw [hp i j h, ite_eq_right hlt.ne']
    · exact hd i j he
  · intro h
    have h' (i j : Fin n) (hij : j < i ∨ blockIndex D i = blockIndex D j) :
        g i j = if i = j then 1 else 0 := by
      by_cases hb : blockIndex B i = blockIndex B j
      · exact h i j hb hij
      · rw [(CuspidalSupport.levi_mem_iff B g).mp hg i j hb,
          ite_eq_right (fun e => hb (congrArg (blockIndex B) e))]
    refine ⟨?_, fun i j he => h' i j (.inr he)⟩
    intro i j hij
    have hlt : j < i := lt_of_not_ge fun hle => hij.not_ge (blockIndex_monotone D hle)
    rw [h' i j (.inl hlt), ite_eq_right hlt.ne']

private theorem block_eq_after (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))
    (i j : Fin n) :
    blockIndex (permutedShape B σ) (B.blockPermutation σ⁻¹ i) =
      blockIndex (permutedShape B σ) (B.blockPermutation σ⁻¹ j) ↔ blockIndex B i = blockIndex B j := by
  unfold permutedShape
  rw [CuspidalSupport.blockIndex_blockPermutation, CuspidalSupport.blockIndex_blockPermutation]
  exact (σ⁻¹).symm.injective.eq_iff

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private theorem conj_entry_identity_iff (w : Equiv.Perm (Fin n))
    (g : GeneralLinear n F.Carrier) (i j : Fin n) :
    MulAut.conj (titsLift F w) g (w i) (w j) = (if w i = w j then 1 else 0) ↔
      g i j = if i = j then 1 else 0 := by
  simp only [MulAut.conj_apply, titsLift_conj_entry, w.injective.eq_iff]
  split
  · next h =>
    subst j
    rw [mul_right_comm, titsDiagonalEntry_mul_self, one_mul]
  · simp [titsDiagonalEntry]

/-- Suppose one coordinate permutation is a block reordering for both shapes.
Inside the transported outer Levi, conjugation takes the first radical to
the radical defined by the transported fine shape. -/
theorem radical_map_inf_levi (B D : BlockShape n)
    (σ : Equiv.Perm (Fin B.length)) (τ : Equiv.Perm (Fin D.length))
    (hw : B.blockPermutation σ⁻¹ = D.blockPermutation τ⁻¹) :
    (D.unipotentSubgroup F.Carrier).map (MulAut.conj (weylRepresentative B σ)).toMonoidHom ⊓
      (permutedShape B σ).leviSubgroup F.Carrier =
    (permutedShape D τ).unipotentSubgroup F.Carrier ⊓
      (permutedShape B σ).leviSubgroup F.Carrier := by
  let w := B.blockPermutation σ⁻¹
  let e := MulAut.conj (titsLift F w)
  have hB (i j : Fin n) : blockIndex (permutedShape B σ) (w i) =
      blockIndex (permutedShape B σ) (w j) ↔ blockIndex B i = blockIndex B j :=
    block_eq_after B σ i j
  have hD (i j : Fin n) : blockIndex (permutedShape D τ) (w i) =
      blockIndex (permutedShape D τ) (w j) ↔ blockIndex D i = blockIndex D j := by
    rw [show w = _ from hw]
    exact block_eq_after D τ i j
  have hlt (i j : Fin n) (h : blockIndex B i = blockIndex B j) : w j < w i ↔ j < i := by
    have hm := (CuspidalSupport.isMinimalRepresentative_iff B (permutedShape B σ) w).mp
      (CuspidalSupport.isMinimalRepresentative_blockPermutation B σ⁻¹)
    refine ⟨fun hji => ?_, hm.1 j i h.symm⟩
    simpa only [Equiv.symm_apply_apply] using hm.2 _ _ ((hB j i).mpr h.symm) hji
  apply Subgroup.ext
  intro y
  obtain ⟨g, rfl⟩ := e.surjective y
  rw [Subgroup.mem_inf, Subgroup.mem_inf]
  refine Iff.trans (and_congr (Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective) Iff.rfl) ?_
  apply and_congr_left
  intro he
  have hg : g ∈ B.leviSubgroup F.Carrier := by
    rw [← weylConj_map_leviSubgroup] at he
    exact (Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective).mp he
  rw [radical_in_levi B D g hg, radical_in_levi _ _ _ he]
  constructor
  · intro h x y
    obtain ⟨i, rfl⟩ := w.surjective x
    obtain ⟨j, rfl⟩ := w.surjective y
    intro hij hp
    have hb := (hB i j).mp hij
    exact (conj_entry_identity_iff F w g i j).mpr
      (h i j hb (hp.imp (hlt i j hb).mp (hD i j).mp))
  · intro h i j hb hp
    exact (conj_entry_identity_iff F w g i j).mp
      (h (w i) (w j) ((hB i j).mpr hb) (hp.imp (hlt i j hb).mpr (hD i j).mpr))

end Intersections

theorem twistedSubgroups : TwistedSubgroupsStatement.{u,v} := by
  intro p _ F K _ _ c hc n
  refine ⟨glTwist_titsLift F c hc, fun C => ⟨glTwist_map_parabolic c hc C,
    glTwist_map_unipotentSubgroup c hc C, glTwist_map_leviSubgroup c hc C,
    glTwist_leviEmbedding_field c hc C⟩, ?_⟩
  intro B A σ hσ
  obtain ⟨_, _, _, _, _, hw₁, h₁, hw₂, h₂, _⟩ := orderedWeyl A
  obtain ⟨_, _, _, _, ρ, _, hρ, hw, _, _, hρ', hw', _⟩ := twistedWeyl A σ hσ
  refine ⟨flattenedParabolic_le F.Carrier B A.rows, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨_, flattenedLeviEquiv_embedding F.Carrier B A.rows m⟩
  · apply (CuspidalSupport.levi_mem_iff B _).mpr
    intro i j hij
    rw [titsLift_entry, ite_eq_right]
    intro he
    exact hij (he ▸ hw₁ j)
  · have h := weylConj_map_leviSubgroup (F := F) A.first A.reversal
    rw [h₁] at h
    exact h
  · rw [hw₂]
    have h := weylConj_map_leviSubgroup (F := F) A.second A.secondOrder
    rw [h₂] at h
    exact h
  · rw [← Subgroup.map_map, glTwist_map_leviSubgroup]
    have h := weylConj_map_leviSubgroup (F := F) B.reverse σ
    rw [hσ.1] at h
    exact h
  · rw [← Subgroup.map_map, glTwist_map_leviSubgroup, hw]
    have h := weylConj_map_leviSubgroup (F := F) A.first.reverse ρ
    rw [hρ] at h
    exact h
  · rw [← Subgroup.map_map, glTwist_map_unipotentSubgroup]
    have h := radical_map_inf_levi F B.reverse A.first.reverse σ ρ hw
    rw [hσ.1, hρ] at h
    exact h
  · rw [← Subgroup.map_map, glTwist_map_leviSubgroup, hw']
    have h := weylConj_map_leviSubgroup (F := F) A.second.reverse
      (A.secondOrder⁻¹ * ρ * thetaWeyl A.secondOrder)
    rw [hρ'] at h
    exact h

end Langlands.Endoscopy.TwistedGL
