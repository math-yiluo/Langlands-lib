import Langlands.Endoscopy.Classical.TitsSplitBCActionSigns
import Langlands.Endoscopy.Classical.TitsSplitBCAction
import Langlands.Endoscopy.Tempered.SplitBCSignedLiftProof

/-! # Levi coordinates of conjugation by the prescribed Tits matrix -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.BC

open GenericIntertwining SplitBC Tempered
open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u

variable {n : ℕ} {a : Signed n}

private theorem recover (k : Kind) (hk : k ≠ .linear) (a : Signed n) :
    Function.LeftInverse (row k a.inverse) (row k a) := by
  intro z
  rw [← row_comp (k := k) a.inverse (a := a) (fun h => (hk h).elim)]
  have h : a.inverse.comp a = Signed.identity n := by
    ext i <;> simp [Signed.comp, Signed.inverse, Signed.identity]
  rw [h]
  rcases coord_cases k z with ⟨i, rfl⟩ | ⟨_, i, rfl⟩ | ⟨hl, hr⟩
  · simp [row_left, Signed.identity]
  · simp [row_rev_left k hk, Signed.identity]
  · exact row_middle _ _ _ hl hr

private theorem compare_entry {k : Kind} (hk : k ≠ .linear) {K : Type*} [Field K]
    {X Y : Square k n K} (h : Y * matrix k K a = matrix k K a * X)
    (i j : Coord k n) : Y (row k a i) (row k a j) * coeff k K a j = coeff k K a i * X i j := by
  have hi := (recover k hk a).injective
  have he := congrArg (fun A : Square k n K => A (row k a i) j) h
  simpa [Matrix.mul_apply, matrix, hi.eq_iff] using he

private theorem coeff_ne {k : Kind} (K : Type*) [Field K] [CharZero K]
    (a : Signed n) (i : Coord k n) : coeff k K a i ≠ 0 := by
  have hl (i : Fin n) : leading k K a i ≠ 0 := by
    rw [leading_eq]
    apply mul_ne_zero (by unfold parSign; simp)
    split
    · exact flipScalar_ne_zero k K
    · exact one_ne_zero
  rcases coord_cases k i with ⟨j, rfl⟩ | ⟨hk, j, rfl⟩ | ⟨h, h'⟩
  · rw [coeff_left]; exact hl j
  · rw [coeff_rev_left k K hk]
    exact mul_ne_zero (by split <;> simp) (inv_ne_zero (hl j))
  · rw [coeff_middle k K a i h h']; simp

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {b : Family} {c d : Cuts n}

private def initial (c : Cuts n) (t : c.ends) (u : Fin (c.width t)) : Fin n :=
  ⟨c.start t + u.val, by have := start_add_width_le c t; omega⟩

private def readLevi (F : PadicField.{u} p) (b : Family) (c : Cuts n)
    (x : c.Blocks F.Carrier) (y : points b (n - c.last) F.Carrier) : Square (kind b) n F.Carrier :=
  (frame F b n).read (LeviBlocks.leviEquiv c (x, y)).val

private theorem read_initial (x : c.Blocks F.Carrier) (y : points b (n - c.last) F.Carrier)
    (t : c.ends) (i j : Fin (c.width t)) :
    readLevi F b c x y (left (kind b) (initial c t i)) (left (kind b) (initial c t j)) =
      (x t).val i j := by
  cases b <;> exact LeviBlocks.leviHom_blockPos c x y.val t i j

private theorem read_opposite (x : c.Blocks F.Carrier) (y : points b (n - c.last) F.Carrier)
    (t : c.ends) (i j : Fin (c.width t)) :
    readLevi F b c x y (left (kind b) (initial c t i)).rev (left (kind b) (initial c t j)).rev =
      ((x t)⁻¹).val j i := by
  cases b <;> exact (LeviBlocks.leviHom_apply c x y.val (.inr (.inr ⟨t, i⟩)) (.inr (.inr ⟨t, j⟩))).trans
    (LeviBlocks.cellMatrix_apply_eq c x⁻¹ t j i)

private theorem read_conj (w : Lift (standardParabolic (b := b) F c) (standardParabolic F d))
    (hw : (frame F b n).read w.rep = matrix (kind b) F.Carrier a)
    (x : c.Blocks F.Carrier) (y : points b (n - c.last) F.Carrier)
    (x' : d.Blocks F.Carrier) (y' : points b (n - d.last) F.Carrier)
    (he : LeviBlocks.leviEquiv d (x', y') = w.levi (LeviBlocks.leviEquiv c (x, y))) :
    readLevi F b d x' y' * matrix (kind b) F.Carrier a =
      matrix (kind b) F.Carrier a * readLevi F b c x y := by
  have hm (g h : points b n F.Carrier) : (frame F b n).read (g * h) =
      (frame F b n).read g * (frame F b n).read h := by cases b <;> rfl
  unfold readLevi
  rw [← hw, ← hm, ← hm, he]
  apply congrArg
  change w.rep * _ * w.rep⁻¹ * w.rep = w.rep * _
  rw [mul_assoc, inv_mul_cancel, mul_one]

variable {B : BlockMap c d}

private theorem initial_hit (k : Kind) (ha : B.Matches a) (t : d.ends) (h : B.sign t = 0)
    (u : Fin (d.width t)) :
    row k a (left k (initial c (B.perm t) (Fin.cast (B.size t).symm u))) =
      left k (initial d t u) := by
  let i := initial c (B.perm t) (Fin.cast (B.size t).symm u)
  have hi : i.val = c.start (B.perm t) + u.val := rfl
  have hs := B.size t
  rw [EvenOrthogonal.Cuts.width] at hs
  obtain ⟨hp, hf⟩ := ha t i (by omega) (by omega)
  have hf' : a.flip i = false := by simpa [h] using hf
  have hp' : a.perm i = initial d t u := by
    apply Fin.ext
    simpa [BlockMap.position, h, hi, initial] using hp
  change row k a (left k i) = _
  rw [row_left, hp', hf']
  rfl

private theorem opposite_hit (k : Kind) (hk : k ≠ .linear) (ha : B.Matches a)
    (t : d.ends) (h : B.sign t ≠ 0) (u : Fin (d.width t)) :
    row k a (left k (initial c (B.perm t) (Fin.cast (B.size t).symm u.rev))).rev =
      left k (initial d t u) := by
  let i := initial c (B.perm t) (Fin.cast (B.size t).symm u.rev)
  have hi : i.val = c.start (B.perm t) + u.rev.val := rfl
  have hs := B.size t
  rw [EvenOrthogonal.Cuts.width] at hs
  obtain ⟨hp, hf⟩ := ha t i (by omega) (by omega)
  have hp' : a.perm i = initial d t u := by
    apply Fin.ext
    simp only [BlockMap.position, h, ↓reduceIte] at hp
    change (a.perm i).val = d.start t + u.val
    have hu := u.isLt
    rw [Fin.val_rev] at hi
    have hw := LeviBlocks.width_eq d t
    omega
  change row k a (left k i).rev = _
  rw [row_rev_left k hk, hp', hf.mpr h, ite_eq_left rfl]

attribute [local instance] SplitBC.padic_charZero

open SplitBCSignedLift (cast_apply cast_inv twist_apply_apply)

variable {x : c.Blocks F.Carrier} {y : points b (n - c.last) F.Carrier}
    {x' : d.Blocks F.Carrier} {y' : points b (n - d.last) F.Carrier}

private theorem compare_blocks (ha : B.Matches a)
    (he : readLevi F b d x' y' * matrix (kind b) F.Carrier a =
      matrix (kind b) F.Carrier a * readLevi F b c x y) :
    x' = B.act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1) x := by
  have hk : kind b ≠ .linear := by cases b <;> decide
  funext t
  apply Units.ext
  ext u v
  let src (z : Fin (d.width t)) := initial c (B.perm t) (Fin.cast (B.size t).symm z)
  by_cases ht : B.sign t = 0
  · have es := coeff_block_straight (kind b) F.Carrier hk ha t ht u v
      (i := src u) (j := src v) rfl rfl
    have hc := compare_entry hk he (left (kind b) (src u)) (left (kind b) (src v))
    dsimp only [src] at hc es
    rw [initial_hit _ ha t ht u, initial_hit _ ha t ht v, read_initial, read_initial, es.1] at hc
    simp only [BlockMap.act, flipBy, ht, ↓reduceIte, BlockMap.read]
    rw [cast_apply (B.size t) (x (B.perm t)) u v]
    apply mul_right_cancel₀ (coeff_ne F.Carrier a (left (kind b) (src v)))
    exact hc.trans (mul_comm _ _)
  · have es := coeff_block_reversed (kind b) F.Carrier hk ha t ht u v
      (i := src u.rev) (j := src v.rev) rfl rfl
    have hc := compare_entry hk he (left (kind b) (src u.rev)).rev (left (kind b) (src v.rev)).rev
    dsimp only [src] at hc es
    rw [opposite_hit _ hk ha t ht u, opposite_hit _ hk ha t ht v, read_initial, read_opposite,
      es.2] at hc
    simp only [BlockMap.act, flipBy, ht, ↓reduceIte, glTwist_one, twist_apply_apply,
      BlockMap.read]
    rw [cast_inv (B.size t) (x (B.perm t)), cast_apply (B.size t) (x (B.perm t))⁻¹ v.rev u.rev]
    apply mul_right_cancel₀ (coeff_ne F.Carrier a (left (kind b) (src v.rev)).rev)
    exact hc.trans (by dsimp only [src]; ac_rfl)

private def mid (b : Family) (c : Cuts n) (z : Index b (n - c.last)) : Coord (kind b) n :=
  ⟨c.last + z.val, by
    have hl := last_le c
    have hz := z.isLt
    cases b <;> simp only [kind, Kind.dim, size] at * <;> omega⟩

private theorem mid_rev (b : Family) (c : Cuts n) (z : Index b (n - c.last)) :
    c.last ≤ (mid b c z).rev.val := by
  have hl := last_le c
  have hz := z.isLt
  rw [Fin.val_rev]
  cases b <;> simp only [mid, kind, Kind.dim, size] at * <;> omega

private theorem mid_hit (ha : Corresponds B a) (z : Index b (n - c.last)) :
    row (kind b) a (mid b c z) = mid b c z := by
  have hl : c.last ≤ (mid b c z).val := Nat.le_add_right _ _
  have hr := mid_rev b c z
  unfold row
  split
  · rename_i h
    obtain ⟨hp, hf⟩ := ha.2.2 ⟨_, h⟩ hl
    dsimp only
    rw [hp, hf]
    rfl
  split
  · rename_i h
    obtain ⟨hp, hf⟩ := ha.2.2 ⟨_, h⟩ hr
    dsimp only
    rw [hp, hf]
    exact Fin.rev_rev _
  · rfl

private theorem read_mid (x : c.Blocks F.Carrier) (y : points b (n - c.last) F.Carrier)
    (i j : Index b (n - c.last)) :
    readLevi F b c x y (mid b c i) (mid b c j) = y.val.val i j := by
  cases b <;> exact LeviBlocks.leviHom_middlePos c x y.val i j

private theorem eq_of_entries {l r : ℕ} {K : Type*} [Field K] (h : l = r)
    (g : points b (n - l) K) (g' : points b (n - r) K)
    (he : ∀ i j : Index b (n - l), g'.val.val
      (Fin.cast (congrArg (fun s => size b (n - s)) h) i)
      (Fin.cast (congrArg (fun s => size b (n - s)) h) j) = g.val.val i j) :
    g' = cast (congrArg (fun s => ↥(points b (n - s) K)) h) g := by
  subst h
  exact Subtype.ext (Units.ext (Matrix.ext he))

private theorem compare_middle (ha : Corresponds B a)
    (he : readLevi F b d x' y' * matrix (kind b) F.Carrier a =
      matrix (kind b) F.Carrier a * readLevi F b c x y) :
    y' = cast (congrArg (fun s => ↥(points b (n - s) F.Carrier)) ha.1) y := by
  apply eq_of_entries (n := n) ha.1 y y'
  intro i j
  have hm (z : Index b (n - c.last)) : mid b c z =
      mid b d (Fin.cast (congrArg (fun s => size b (n - s)) ha.1) z) :=
    Fin.ext (congrArg (· + z.val) ha.1)
  have hc := compare_entry (by cases b <;> decide) he (mid b c i) (mid b c j)
  have hs (z : Index b (n - c.last)) := coeff_fixed_tail (kind b) F.Carrier ha.2.2 (mid b c z)
    (Nat.le_add_right _ _) (mid_rev _ _ _)
  rw [mid_hit ha, mid_hit ha, hs i, hs j, read_mid, hm i, hm j, read_mid] at hc
  exact mul_right_cancel₀ (by simp : (-1 : F.Carrier) ^ a.flips.card ≠ 0) (hc.trans (mul_comm _ _))

/-- The prescribed matrix determines the lift's action on every Levi factor. -/
theorem acts_of_read (ha : Corresponds B a)
    (w : Lift (standardParabolic (b := b) F c) (standardParabolic F d))
    (hw : (frame F b n).read w.rep = matrix (kind b) F.Carrier a) : Acts F b B ha.1 w := by
  intro x y
  obtain ⟨⟨x', y'⟩, he⟩ := (LeviBlocks.leviEquiv d).surjective
    (w.levi (LeviBlocks.leviEquiv c (x, y)))
  have eq := read_conj w hw x y x' y' he
  exact he.symm.trans (congrArg (LeviBlocks.leviEquiv d)
    (Prod.ext (compare_blocks ha.2.1 eq) (compare_middle ha eq)))

end Langlands.Endoscopy.ClassicalTits.BC
