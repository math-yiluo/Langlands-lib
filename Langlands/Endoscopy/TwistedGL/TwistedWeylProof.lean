import Langlands.Endoscopy.TwistedGL.TwistedWeylStatement
import Langlands.Endoscopy.TwistedGL.OrderedWeylProof
import Langlands.Representation.NormalizedIntertwining.RefinementWeyl
import Mathlib.Order.Preorder.Finite

/-! # The twisted Weyl action in the two GL block orders -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining

variable {n : ℕ}

/-- Reversing the rows and the places in each row reverses the flattened order.
This applies both to a list of slots and to a list of coordinates. -/
private theorem rev_numbering {m : ℕ} (L : Fin m → ℕ) (i : Fin m) (a : Fin (L i.rev)) :
    (finSigmaFinEquiv (n := fun j => L j.rev) ⟨i, a⟩).val =
      (finSigmaFinEquiv (n := L) ⟨i.rev, a.rev⟩).rev.val := by
  let R := fun j : Fin m => L j.rev
  have h : ∑ j, L j = ∑ j, R j := (Equiv.sum_comp Fin.revPerm L).symm
  let e := finSigmaFinEquiv (n := R)
  let g := fun q : (i : Fin m) × Fin (R i) =>
    Fin.cast h (finSigmaFinEquiv (n := L) ⟨q.1.rev, q.2.rev⟩).rev
  let f := fun k : Fin (∑ j, R j) => g (e.symm k)
  have hf : StrictMono f := by
    intro x y hxy
    obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨k, c⟩, rfl⟩ := e.surjective y
    simp only [f, e.symm_apply_apply]
    simp only [g, Fin.cast_lt_cast, Fin.rev_lt_rev]
    apply BlockShape.finSigmaFinEquiv_lt_of
    rcases (BlockShape.finSigmaFinEquiv_lt_iff _ _).mp hxy with hjk | ⟨hjk, hbc⟩
    · exact Or.inl (Fin.rev_lt_rev.mpr hjk)
    · change j = k at hjk
      subst k
      exact Or.inr ⟨rfl, Fin.rev_lt_rev.mpr hbc⟩
  have he := congrFun hf.eq_id (e ⟨i, a⟩)
  simp only [f, e.symm_apply_apply, id_eq] at he
  exact congrArg Fin.val he.symm

section Coordinates

variable (C : BlockShape n) (p q : Equiv.Perm (Fin C.length))

/-- Coordinate reversal reverses the block index and the position inside its block. -/
theorem rev_index_reverse (i : Fin C.length) (a : Fin (C.size i.rev)) :
    (C.reverse.index i a).rev = C.index i.rev a.rev := by
  apply Fin.rev_eq_iff.mpr
  apply Fin.ext
  change _ = ((Fin.cast C.sum_eq (finSigmaFinEquiv (n := C.size) ⟨i.rev, a.rev⟩)).rev).val
  rw [← Fin.cast_rev]
  exact rev_numbering C.size i a

private theorem lift_mul :
    C.blockPermutation (p * q)⁻¹ =
      (permutedShape C q).blockPermutation p⁻¹ * C.blockPermutation q⁻¹ := by
  apply Equiv.ext
  intro z
  obtain ⟨⟨j, a⟩, rfl⟩ := C.indexEquiv.surjective z
  obtain ⟨i, rfl⟩ := (p * q).symm.surjective j
  refine (C.blockPermutation_index (p * q)⁻¹ i a).trans ?_
  change _ = (permutedShape C q).blockPermutation p⁻¹
    (C.blockPermutation q⁻¹ (C.index (q⁻¹ (p⁻¹ i)) a))
  symm
  exact (congrArg ((permutedShape C q).blockPermutation p⁻¹)
    (C.blockPermutation_index q⁻¹ (p⁻¹ i) a)).trans
    ((permutedShape C q).blockPermutation_index p⁻¹ i a)

private theorem lift_congr {D : BlockShape n} (h : C = D)
    {s : Equiv.Perm (Fin D.length)} (hp : HEq p s) :
    C.blockPermutation p⁻¹ = D.blockPermutation s⁻¹ ∧
    permutedShape C p = permutedShape D s := by
  subst D
  cases eq_of_heq hp
  exact ⟨rfl, rfl⟩

private theorem lift_after {D : BlockShape n} (h : permutedShape C q = D)
    {s : Equiv.Perm (Fin D.length)} (hp : HEq p s) :
    C.blockPermutation (p * q)⁻¹ = D.blockPermutation s⁻¹ * C.blockPermutation q⁻¹ ∧
    permutedShape C (p * q) = permutedShape D s := by
  have he := lift_congr (permutedShape C q) p h hp
  exact ⟨(lift_mul C p q).trans (congrArg (· * C.blockPermutation q⁻¹) he.1), he.2⟩

/-- The twisted slot permutation takes the reversed source to the reversed target. -/
theorem permutedShape_thetaWeyl : permutedShape C.reverse (thetaWeyl p) =
    (permutedShape C p).reverse := by
  refine BlockShape.ext_of_size rfl fun i => ?_
  change C.size (p⁻¹ i.rev).rev.rev = C.size (p⁻¹ i.rev)
  rw [Fin.rev_rev]

private theorem index_congr {D : BlockShape n} (h : C = D)
    {i : Fin C.length} {j : Fin D.length} {a : Fin (C.size i)} {b : Fin (D.size j)}
    (hi : i.val = j.val) (ha : a.val = b.val) : C.index i a = D.index j b := by
  subst D
  obtain rfl : i = j := Fin.ext hi
  obtain rfl : a = b := Fin.ext ha
  rfl

/-- Twisting a coordinate permutation agrees with twisting its action on slots. -/
theorem thetaWeyl_blockPermutation : thetaWeyl (C.blockPermutation p⁻¹) =
    C.reverse.blockPermutation (thetaWeyl p)⁻¹ := by
  apply Equiv.ext
  intro z
  obtain ⟨⟨j, a⟩, rfl⟩ := C.reverse.indexEquiv.surjective z
  obtain ⟨i, rfl⟩ := (thetaWeyl p).symm.surjective j
  refine Eq.trans ?_ (C.reverse.blockPermutation_index (thetaWeyl p)⁻¹ i a).symm
  let b := Fin.cast (congrArg C.size (Fin.rev_rev (p⁻¹ i.rev))) a.rev
  have h : (C.reverse.index ((thetaWeyl p)⁻¹ i) a).rev = C.index (p⁻¹ i.rev) b :=
    (rev_index_reverse C _ a).trans (index_congr C rfl (congrArg Fin.val (Fin.rev_rev _)) rfl)
  change (C.blockPermutation p⁻¹ (C.reverse.index ((thetaWeyl p)⁻¹ i) a).rev).rev = _
  rw [h, C.blockPermutation_index]
  apply Fin.rev_eq_iff.mpr
  refine Eq.trans ?_ (congrArg Fin.rev (index_congr _ (permutedShape_thetaWeyl C p) (i := i)
    (j := i) (a := a) (b := b.rev) rfl ?_)).symm
  · exact ((rev_index_reverse (permutedShape C p) i b.rev).trans
      (congrArg ((permutedShape C p).index i.rev) (Fin.rev_rev b))).symm
  · exact (congrArg Fin.val (Fin.rev_rev a).symm).trans
      (congrArg Fin.val (Fin.cast_rev a.rev (congrArg C.size (Fin.rev_rev (p⁻¹ i.rev)))))

end Coordinates

private theorem transport_perm {m l : ℕ} (h : m = l) (τ : Equiv.Perm (Fin m)) :
    ∃ ρ : Equiv.Perm (Fin l), HEq τ ρ ∧ ∀ k, ρ (k.cast h) = (τ k).cast h := by
  subst l
  exact ⟨τ, HEq.rfl, fun _ => rfl⟩

private theorem numbering_congr {m : ℕ} {L R : Fin m → ℕ} (h : ∀ i, L i = R i)
    (i : Fin m) (a : Fin (L i)) :
    (finSigmaFinEquiv (n := L) ⟨i, a⟩).val =
      (finSigmaFinEquiv (n := R) ⟨i, a.cast (h i)⟩).val := by
  cases funext h
  rfl

namespace Strings

variable {B : BlockShape n} (A : Strings B) {σ : Equiv.Perm (Fin B.length)}

private theorem theta_length : (B.reverse.flatten A.thetaRows).length = A.first.length :=
  Equiv.sum_comp Fin.revPerm (fun i => (A.rows i).length)

private theorem theta_slot (i : Fin B.length) (a : Fin (A.rows i.rev).length) :
    Fin.cast A.theta_length (B.reverse.flattenBlockEquiv A.thetaRows ⟨i, a⟩) =
      (B.flattenBlockEquiv A.rows ⟨i.rev, a.rev⟩).rev :=
  Fin.ext (rev_numbering (fun j => (A.rows j).length) i a)

/-- Concatenation commutes with simultaneous reversal of the two indices. -/
theorem flatten_thetaRows : B.reverse.flatten A.thetaRows = A.first.reverse := by
  refine BlockShape.ext_of_size A.theta_length fun k => ?_
  obtain ⟨⟨i, a⟩, rfl⟩ := (B.reverse.flattenBlockEquiv A.thetaRows).surjective k
  refine (B.reverse.flatten_size_flattenBlockEquiv A.thetaRows ⟨i, a⟩).trans ?_
  change (A.rows i.rev).size a.rev = A.first.size
    (Fin.cast A.theta_length (B.reverse.flattenBlockEquiv A.thetaRows ⟨i, a⟩)).rev
  refine (B.flatten_size_flattenBlockEquiv A.rows ⟨i.rev, a.rev⟩).symm.trans ?_
  exact congrArg A.first.size ((congrArg Fin.rev (A.theta_slot i a)).trans (Fin.rev_rev _)).symm

private theorem mem_support_iff (i : Fin B.length) (a : ℤ) :
    a ∈ A.support i ↔ 0 < A.width i a := by
  constructor
  · intro ha
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ha
    exact Finset.sum_pos (fun y _ => A.dimension_pos i y.1)
      ⟨x, Finset.mem_filter.mpr ⟨hx, he⟩⟩
  · intro hp
    obtain ⟨x, hx⟩ := Finset.nonempty_of_sum_ne_zero hp.ne'
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mp hx⟩

private theorem levels_congr {i j : Fin B.length} (h : A.support i = A.support j)
    (a : Fin (A.rows i).length) :
    (A.levels i a).val = (A.levels j (a.cast (congrArg Finset.card h))).val := by
  suffices aux : ∀ {s t : Finset ℤ} (h : s = t) (a : Fin s.card),
      (s.orderIsoOfFin rfl a.rev).val =
        (t.orderIsoOfFin rfl (a.cast (congrArg Finset.card h)).rev).val from aux h a
  rintro s t rfl a
  rfl

/-- In the common indexing the refined permutation sends the reversed source
slot to the same place in the matching target row. -/
private theorem first_slots (h : A.Matches σ) :
    ∃ ρ : Equiv.Perm (Fin A.first.length),
      HEq (refinedPermutation B.reverse A.thetaRows σ) ρ ∧
      ∀ k, (A.label (ρ k)).1 = σ (A.label k.rev).1.rev ∧
        A.exponent (ρ k) = -A.exponent k.rev := by
  obtain ⟨ρ, he, hr⟩ := transport_perm A.theta_length (refinedPermutation B.reverse A.thetaRows σ)
  have hs (i : Fin B.length) : A.support (σ⁻¹ i).rev = A.support i := by
    ext a
    rw [A.mem_support_iff, A.mem_support_iff, ← h.2 i a, A.width_neg]
  have hl (i : Fin B.length) : (A.rows (σ⁻¹ i).rev).length = (A.rows i).length :=
    congrArg Finset.card (hs i)
  refine ⟨ρ, he, fun k => ?_⟩
  obtain ⟨z, rfl⟩ := (finCongr A.theta_length).surjective k
  obtain ⟨⟨j, a⟩, rfl⟩ := (B.reverse.flattenBlockEquiv A.thetaRows).surjective z
  obtain ⟨i, rfl⟩ := σ.symm.surjective j
  let x := B.reverse.flattenBlockEquiv A.thetaRows ⟨σ⁻¹ i, a⟩
  let y := B.flattenBlockEquiv A.rows ⟨(σ⁻¹ i).rev, a.rev⟩
  have hsrc : (x.cast A.theta_length).rev = y := by
    exact (congrArg Fin.rev (A.theta_slot (σ⁻¹ i) a)).trans (Fin.rev_rev y)
  have htgt : ρ (x.cast A.theta_length) = B.flattenBlockEquiv A.rows ⟨i, a.cast (hl i)⟩ := by
    refine (hr x).trans (Fin.ext ?_)
    exact (refinedPermutation_apply_val B.reverse A.thetaRows σ i a).trans
      (numbering_congr hl i a)
  change (A.label (ρ (x.cast A.theta_length))).1 = σ (A.label (x.cast A.theta_length).rev).1.rev ∧
    A.exponent (ρ (x.cast A.theta_length)) = -A.exponent (x.cast A.theta_length).rev
  rw [htgt, hsrc]
  constructor
  · simp only [y, label, Equiv.symm_apply_apply, Fin.rev_rev]
    exact (σ.apply_symm_apply i).symm
  · simp only [y, A.exponent_flattenBlockEquiv]
    exact (A.levels_congr (hs i) a).symm.trans
      ((neg_neg _).symm.trans (congrArg Neg.neg (A.levels_rev (σ⁻¹ i).rev a).symm))

private theorem first_action (h : A.Matches σ)
    (ρ : Equiv.Perm (Fin A.first.length))
    (hr : ∀ k, (A.label (ρ k)).1 = σ (A.label k.rev).1.rev ∧
      A.exponent (ρ k) = -A.exponent k.rev) :
    permutedShape A.first.reverse ρ = A.first ∧
      ρ * thetaWeyl A.reversal = A.reversal * ρ := by
  constructor
  · refine BlockShape.ext_of_size rfl fun k => ?_
    obtain ⟨i, rfl⟩ := ρ.surjective k
    change A.first.size (ρ.symm (ρ i)).rev = A.first.size (ρ i)
    rw [Equiv.symm_apply_apply]
    change A.width (A.label i.rev).1 (A.exponent i.rev) =
      A.width (A.label (ρ i)).1 (A.exponent (ρ i))
    rw [(hr i).1, (hr i).2, ← h.2 _ (-A.exponent i.rev), neg_neg,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply, Fin.rev_rev]
  · have hext (i j : Fin A.first.length) (hi : (A.label i).1 = (A.label j).1)
        (ha : A.exponent i = A.exponent j) : i = j := by
      apply le_antisymm <;> apply le_of_not_gt <;> rw [A.first_lt_iff, hi, ha] <;> simp
    apply Equiv.ext
    intro i
    change ρ (A.reversal i.rev).rev = A.reversal (ρ i)
    apply hext
    · simp only [(hr _).1, Fin.rev_rev, A.label_reversal]
    · rw [(hr _).2, Fin.rev_rev, A.exponent_reversal, A.exponent_reversal, (hr i).2]

private theorem outer_intertwines
    (ρ : Equiv.Perm (Fin A.first.length))
    (hρ : permutedShape A.first.reverse ρ = A.first)
    (hw : outer B σ = A.first.reverse.blockPermutation ρ⁻¹)
    (hc : ρ * thetaWeyl A.reversal = A.reversal * ρ) :
    outer B σ * thetaWeyl A.w₁ = A.w₁ * outer B σ := by
  have hθ : permutedShape A.first.reverse (thetaWeyl A.reversal) = A.first.reverse :=
    (permutedShape_thetaWeyl A.first A.reversal).trans
      (congrArg BlockShape.reverse A.permutedShape_reversal)
  calc
    _ = A.first.reverse.blockPermutation (ρ * thetaWeyl A.reversal)⁻¹ := by
      rw [hw, w₁, thetaWeyl_blockPermutation]
      exact (lift_after A.first.reverse ρ (thetaWeyl A.reversal) hθ (s := ρ) HEq.rfl).1.symm
    _ = A.w₁ * outer B σ := by
      rw [hc, hw]
      exact (lift_after A.first.reverse A.reversal ρ hρ (s := A.reversal) HEq.rfl).1

private theorem second_action
    (ρ : Equiv.Perm (Fin A.first.length))
    (hρ : permutedShape A.first.reverse ρ = A.first)
    (hw : outer B σ = A.first.reverse.blockPermutation ρ⁻¹) :
    let ρ' := A.secondOrder⁻¹ * ρ * thetaWeyl A.secondOrder
    permutedShape A.second.reverse ρ' = A.second ∧
      A.wPrime σ = A.second.reverse.blockPermutation ρ'⁻¹ := by
  have hθ : permutedShape A.second.reverse (thetaWeyl A.secondOrder) = A.first.reverse :=
    (permutedShape_thetaWeyl A.second A.secondOrder).trans
      (congrArg BlockShape.reverse A.permutedShape_secondOrder)
  have h₁ := lift_after A.second.reverse (A.secondOrder⁻¹ * ρ) (thetaWeyl A.secondOrder)
    hθ (s := A.secondOrder⁻¹ * ρ) HEq.rfl
  have h₂ := lift_after A.first.reverse A.secondOrder⁻¹ ρ hρ (s := A.secondOrder⁻¹) HEq.rfl
  constructor
  · exact h₁.2.trans (h₂.2.trans rfl)
  · change A.w₂⁻¹ * outer B σ * thetaWeyl A.w₂ =
      A.second.reverse.blockPermutation (A.secondOrder⁻¹ * ρ * thetaWeyl A.secondOrder)⁻¹
    refine Eq.trans ?_ h₁.1.symm
    rw [hw]
    exact congrArg₂ (· * ·) h₂.1.symm ((congrArg thetaWeyl A.w₂_eq).trans
      (thetaWeyl_blockPermutation A.second A.secondOrder))

private theorem second_weights
    (ρ : Equiv.Perm (Fin A.first.length)) (hr : ∀ k, A.exponent (ρ k) = -A.exponent k.rev) :
    let ρ' := A.secondOrder⁻¹ * ρ * thetaWeyl A.secondOrder
    (∀ i, A.exponent (A.secondOrder (ρ' i)) = -A.exponent (A.secondOrder i.rev)) ∧
    (∀ i j, i < j → ρ' j < ρ' i →
      A.exponent (A.secondOrder i.rev) = A.exponent (A.secondOrder j.rev)) := by
  intro ρ'
  have ha (i : Fin A.first.length) : A.exponent (A.secondOrder (ρ' i)) =
      -A.exponent (A.secondOrder i.rev) := by
    change A.exponent (A.secondOrder (A.secondOrder.symm (ρ (A.secondOrder i.rev).rev))) = _
    rw [Equiv.apply_symm_apply, hr, Fin.rev_rev]
  refine ⟨ha, fun i j hij hji => ?_⟩
  have hanti : Antitone (fun k => A.exponent (A.secondOrder k)) := by
    apply antitone_iff_forall_lt.mpr
    intro k l hkl
    rcases (A.second_lt_iff k l).mp hkl with h | ⟨h, _⟩
    · exact h.le
    · exact h.ge
  refine le_antisymm (hanti (Fin.rev_lt_rev.mpr hij).le) ?_
  have h : A.exponent (A.secondOrder (ρ' i)) ≤ A.exponent (A.secondOrder (ρ' j)) :=
    hanti hji.le
  rwa [ha, ha, neg_le_neg_iff] at h

end Strings

/-- Twisted block permutations in the two GL orders and equality of weights on inversions. -/
theorem twistedWeyl : TwistedWeylStatement := by
  intro n B A σ h w D τ
  obtain ⟨ρ, he, hr⟩ := A.first_slots h
  obtain ⟨hρ, hc⟩ := A.first_action h ρ hr
  have hl := lift_congr D τ A.flatten_thetaRows he
  have hw : w = A.first.reverse.blockPermutation ρ⁻¹ :=
    (refined_blockPermutation B.reverse A.thetaRows σ).symm.trans hl.1
  have hw₁ := A.outer_intertwines ρ hρ hw hc
  obtain ⟨hs, hw'⟩ := A.second_action ρ hρ hw
  refine ⟨A.flatten_thetaRows, hl.2.trans hρ, hw₁, ?_, ρ, he, hρ, hw, hr, hc, hs, hw',
    A.second_weights ρ (fun k => (hr k).2)⟩
  change A.w₂⁻¹ * w * thetaWeyl A.w₂ = _
  change w * thetaWeyl A.w₁ = A.w₁ * w at hw₁
  rw [mul_assoc _ w (thetaWeyl A.w₁), hw₁, ← mul_assoc _ A.w₁ w, inv_mul_cancel_right]

end Langlands.Endoscopy.TwistedGL
