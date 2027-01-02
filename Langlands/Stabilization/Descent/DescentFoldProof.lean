import Langlands.Stabilization.Descent.DescentFold
import Langlands.Stabilization.Descent.NonstandardDiagramWeightsProof

/-! # The multiple edge and pairing parity under first return -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients StableParameters TwistedElliptic GeometricRoot
open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentRank EndoscopicTorus

namespace DescentGeometry

variable {F : Type} [Field F] {G B : Pinned F} {T : Triple G B} {i : Vertex B}
  {a : ℚ} {k : Kind}

private abbrev entry (T : Triple G B) {i : Vertex B} (x y : component i) : ℤ :=
  G.datum.datum.pairing (T.τ x.val.val) (T.τ y.val.val)

/-- The numbering transposes the two pairings, so within either level the
first pairing is symmetric. -/
private theorem symmetric (h : Numbered T i a k) (x y : component i)
    (he : scales T i x = scales T i y) : entry T x y = entry T y x := by
  have key {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {b : Fin n → ℚ}
      (hm : HasNumbering T i M b) : B.datum.datum.pairing x.val.val y.val.val = entry T y x := by
    obtain ⟨e, h₁, h₂, _⟩ := hm
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    exact (h₂ u v).trans (h₁ v u).symm
  have ht : B.datum.datum.pairing x.val.val y.val.val = entry T y x := by
    cases k with
    | identity => exact False.elim h
    | BC _ | CB _ => exact key h.2
    | F4 | G2 => exact key h
  have hp := Bound.pairing T x.val.val y.val.val
  unfold scales at he
  rw [ht, ← he] at hp
  exact Int.cast_injective (α := ℚ) (mul_left_cancel₀ (T.roots x.val.val).1.ne' hp)

/-- Use the direction of the multiple edge with entry `-1`, from high to low. -/
private theorem multipleEdge (h : Numbered T i a k) :
    ∃ x y : component i, scales T i x = a ∧ entry T y x = -1 ∧
      ((k ≠ .G2 ∧ scales T i y = 2 * a) ∨ (k = .G2 ∧ scales T i y = 3 * a)) := by
  cases k with
  | identity => exact False.elim h
  | BC n =>
    obtain ⟨hn, e, h₁, _, hb⟩ := h
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    refine ⟨e u, e v, ?_, (h₁ v u).trans ?_, .inl ⟨by simp, ?_⟩⟩
    · simp only [hb, ite_eq_right (show u.val + 1 ≠ n by dsimp [u]; omega)]
    · simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, u, v]
      split_ifs <;> omega
    · simp only [hb, ite_eq_left (show v.val + 1 = n by dsimp [v]; omega)]
  | CB n =>
    obtain ⟨hn, e, h₁, _, hb⟩ := h
    let u : Fin n := ⟨n - 1, by omega⟩
    let v : Fin n := ⟨n - 2, by omega⟩
    refine ⟨e u, e v, ?_, (h₁ v u).trans ?_, .inl ⟨by simp, ?_⟩⟩
    · simp only [hb, ite_eq_left (show u.val + 1 = n by dsimp [u]; omega)]
    · simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff, u, v]
      split_ifs <;> omega
    · simp only [hb, ite_eq_right (show v.val + 1 ≠ n by dsimp [v]; omega)]
  | F4 =>
    obtain ⟨e, h₁, _, hb⟩ := h
    exact ⟨e 1, e 2, hb 1, h₁ 2 1, .inl ⟨by simp, hb 2⟩⟩
  | G2 =>
    obtain ⟨e, h₁, _, hb⟩ := h
    exact ⟨e 0, e 1, hb 0, h₁ 1 0, .inr ⟨rfl, hb 1⟩⟩

variable [NumberField F] {V : Finset (Place F)} {A : Input F V} {P : A.Parameters}
  {p : Pair P.source} {W : Row P p T} {D : Cycle W i}

private theorem liftRestriction (hw : W.Realized) (hd : D.Valid) (d : Fin D.R.copies)
    (x : component i) : (D.lift d x).val.toRoot.restricted =
      (W.ambient (D.copies.index d x)).toRoot.restricted := by
  obtain ⟨n, hn⟩ := hd.lift d x
  let : Finite W.frame.T.OrbitRoot := Finite.of_equiv _ W.index
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr
    (show W.twist ^ n ∈ Subgroup.zpowers W.twist from ⟨n, rfl⟩))
  rw [← hn, ← hm]
  clear hn hm
  change resCh (T := W.frame.T) ((W.twist ^ m) _).α = resCh _
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hw.twist_root, resCh_twist, ih]

/-- A long restriction cannot have the same lift on the two sides. -/
private theorem partnerOfLong (hw : W.Realized) (j : B.datum.I)
    (hl : (W.ambient j).toRoot.Long) : (W.partner j).toRoot.Short := by
  have hn : ¬ (W.ambient j).toRoot.Short := by
    intro hs
    have e := W.geom.twist.S_of_long ((W.geom.long_iff _).mp hl)
    rw [(W.geom.short_iff _).mp hs] at e
    norm_num at e
  rcases hw.matched j with he | ⟨hs, _⟩ | ⟨_, hs, _⟩
  · have h₁ := ((hw.left_iff (W.ambient j)).mpr ⟨j, 0, by simp⟩).2
    have h₂ := ((hw.right_iff (W.ambient j)).mpr ⟨j, 0, by simp [he]⟩).1
    rw [Root.scale, ite_eq_right hn, pow_one, h₂, Root.sign, ite_eq_left hl] at h₁
    have h := congrArg (fun u : ℂˣ => (u : ℂ)) h₁
    norm_num at h
  · exact (hn hs).elim
  · exact hs

private theorem longRow (hw : W.Realized) (j l : B.datum.I)
    (hl : (W.ambient j).toRoot.Long) :
    Even (G.datum.datum.pairing (T.τ j) (T.τ l)) := by
  obtain ⟨b, hb⟩ := hl
  rw [hw.left_pairing]
  change Even (latticePairing _ (W.ambient j).toRoot.restricted _)
  rw [← hb, map_add, LinearMap.add_apply]
  exact ⟨_, rfl⟩

private theorem shortColumn (hw : W.Realized) (j l : B.datum.I)
    (hs : (W.ambient l).toRoot.Short) :
    Even (G.datum.datum.pairing (T.τ j) (T.τ l)) := by
  rw [hw.left_sum, Root.scale, ite_eq_left hs, Nat.cast_ofNat, two_mul]
  exact ⟨_, rfl⟩

namespace Cycle

private theorem copyEntry (D : Cycle W i) (d : Fin D.R.copies) (x y : component i) :
    entry T x y = G.datum.datum.pairing (T.τ (D.copies.index d x)) (T.τ (D.copies.index d y)) := by
  simpa only [ite_true, entry, Copies.index] using (D.copies.first d d x y).symm

private theorem turnOrder (hd : D.Valid) :
    (orderOf D.turn = 2 ∧ D.R.host ≠ .triality) ∨
      (orderOf D.turn = 3 ∧ D.R.host = .triality) := by
  have h := hd.shape
  rw [hd.order]
  cases hh : D.R.host <;> rw [hh] at h
  · exact .inl ⟨h.2.2, by simp⟩
  · exact .inl ⟨h.2.2, by simp⟩
  · exact .inl ⟨h.2.2, by simp⟩
  · exact .inl ⟨h.2, by simp⟩
  · exact .inr ⟨h.2, rfl⟩

private theorem lengths (hd : D.Valid) (x : D.factor) :
    D.length x = 1 ∨ D.length x = orderOf D.turn := by
  have hp : Nat.Prime (orderOf D.turn) := by
    rcases turnOrder hd with ⟨ho, _⟩ | ⟨ho, _⟩ <;> rw [ho] <;> decide
  apply (Nat.dvd_prime hp).mp
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  change D.turn^[orderOf D.turn] x = x
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

/-- The scale after removing the common cycle period. -/
private def unitsOfPeriod (D : Cycle W i) (d : Fin D.R.copies) (x : component i) : ℕ :=
  D.length (D.lift d x) * (W.partner (D.copies.index d x)).toRoot.scale

private theorem scaleEq (hd : D.Valid) (d : Fin D.R.copies) (x : component i) :
    scales T i x = (D.R.period : ℚ) * D.unitsOfPeriod d x := by
  rw [hd.scale d x, unitsOfPeriod, Nat.cast_mul, Nat.cast_mul, mul_assoc]

private theorem unitsEq (hd : D.Valid) (d : Fin D.R.copies) (x y : component i) (r : ℕ)
    (h : scales T i y = (r : ℚ) * scales T i x) :
    D.unitsOfPeriod d y = r * D.unitsOfPeriod d x := by
  rw [scaleEq hd d y, scaleEq hd d x, mul_left_comm] at h
  have hp : (D.R.period : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr D.R.period_pos.ne'
  exact_mod_cast mul_left_cancel₀ hp h

private theorem unitsCases (D : Cycle W i) (d : Fin D.R.copies) (x : component i) :
    D.unitsOfPeriod d x = D.length (D.lift d x) ∨
      (D.unitsOfPeriod d x = 2 * D.length (D.lift d x) ∧
        (W.partner (D.copies.index d x)).toRoot.Short) := by
  unfold unitsOfPeriod Root.scale
  split
  · exact .inr ⟨mul_comm _ _, by assumption⟩
  · exact .inl (mul_one _)

/-- On the even path a fixed lift is long, forcing a short partner. -/
private theorem evenPathUnits (hw : W.Realized) (hd : D.Valid) (hr : D.ReturnBounds)
    (d : Fin D.R.copies) {m : ℕ} (hh : D.R.host = .evenA m) (x : component i) :
    D.unitsOfPeriod d x = 2 ∨ D.unitsOfPeriod d x = 4 := by
  rcases lengths hd (D.lift d x) with ht | ht
  · have hl := Root.long_of_restricted (liftRestriction hw hd d x) (hr.path m hh _ ht)
    left
    rw [unitsOfPeriod, ht, one_mul, Root.scale, ite_eq_left (partnerOfLong hw _ hl)]
  · have ho := hd.shape
    rw [hh] at ho
    rw [hd.order, ho.2.2] at ht
    rcases D.unitsCases d x with h | ⟨h, _⟩ <;> omega

/-- Outside the even path, the high end of the multiple edge has unit
partner scale. A long lift would make its `-1` entry even. -/
private theorem edgeUnits (hw : W.Realized) (hd : D.Valid) (hr : D.ReturnBounds)
    (d : Fin D.R.copies) (hh : ∀ m, D.R.host ≠ .evenA m)
    (x y : component i) (he : entry T y x = -1) :
    D.unitsOfPeriod d y = D.length (D.lift d y) := by
  have hs : ¬ (W.ambient (D.copies.index d y)).toRoot.Short := fun h =>
    hr.ordinary hh _ (Root.short_of_restricted (liftRestriction hw hd d y).symm h)
  have hl : ¬ (W.ambient (D.copies.index d y)).toRoot.Long := by
    intro h
    have ev := longRow hw _ (D.copies.index d x) h
    rw [← D.copyEntry d y x, he] at ev
    obtain ⟨n, hn⟩ := ev
    omega
  have hp : ¬ (W.partner (D.copies.index d y)).toRoot.Short := by
    rcases hw.matched (D.copies.index d y) with h | ⟨h, _⟩ | ⟨h, _⟩
    · rwa [← h]
    · exact (hs h).elim
    · exact (hl h).elim
  rw [unitsOfPeriod, Root.scale, ite_eq_right hp, mul_one]

/-- The smaller level in units of the common period. -/
private def baseUnits : Shape → ℕ
  | .evenA _ => 2
  | .oddA _ | .orthogonal _ | .exceptional | .triality => 1

private theorem ratio (hw : W.Realized) (hd : D.Valid) (hr : D.ReturnBounds)
    (d : Fin D.R.copies) (ha : 0 < a) (hn : Numbered T i a k) :
    (k = .G2 ↔ D.R.host = .triality) ∧
      ∀ (z : component i) (r : ℕ), scales T i z = (r : ℚ) * a →
        D.unitsOfPeriod d z = r * baseUnits D.R.host := by
  obtain ⟨x, y, hx, he, hy⟩ := multipleEdge hn
  have rel : (k ≠ .G2 ∧ D.unitsOfPeriod d y = 2 * D.unitsOfPeriod d x) ∨
      (k = .G2 ∧ D.unitsOfPeriod d y = 3 * D.unitsOfPeriod d x) := by
    rcases hy with ⟨hk, h⟩ | ⟨hk, h⟩
    · exact .inl ⟨hk, unitsEq hd d x y 2 (by rw [hx, h, Nat.cast_ofNat])⟩
    · exact .inr ⟨hk, unitsEq hd d x y 3 (by rw [hx, h, Nat.cast_ofNat])⟩
  have key : (k = .G2 ↔ D.R.host = .triality) ∧ D.unitsOfPeriod d x = baseUnits D.R.host := by
    by_cases hf : ∃ m, D.R.host = .evenA m
    · obtain ⟨m, hm⟩ := hf
      have h₁ := evenPathUnits hw hd hr d hm x
      have h₂ := evenPathUnits hw hd hr d hm y
      rw [hm, baseUnits]
      rcases rel with ⟨hk, h⟩ | ⟨_, h⟩
      · exact ⟨iff_of_false hk (by simp), by omega⟩
      · omega
    push Not at hf
    have hb : baseUnits D.R.host = 1 := by
      cases hh : D.R.host with
      | evenA m => exact (hf m hh).elim
      | _ => rfl
    rw [hb]
    have hpos : D.unitsOfPeriod d x ≠ 0 := by
      intro h
      rw [← hx, scaleEq hd d x, h, Nat.cast_zero, mul_zero] at ha
      exact (lt_irrefl _ ha)
    have ey := edgeUnits hw hd hr d hf x y he
    have ht := lengths hd (D.lift d y)
    rcases turnOrder hd with ⟨ho, hh⟩ | ⟨ho, hh⟩
    · rcases rel with ⟨hk, h⟩ | ⟨_, h⟩
      · exact ⟨iff_of_false hk hh, by omega⟩
      · omega
    · rcases rel with ⟨_, h⟩ | ⟨hk, h⟩
      · omega
      · exact ⟨iff_of_true hk hh, by omega⟩
  refine ⟨key.1, fun z r hz => ?_⟩
  rw [← key.2]
  exact unitsEq hd d x z r (by rw [hx, hz])

/-- At equal scales a short partner gives an even entry in either orientation. -/
private theorem evenOrLength (hw : W.Realized) (d : Fin D.R.copies)
    (hn : Numbered T i a k) (x y : component i) (he : scales T i x = scales T i y) :
    Even (entry T x y) ∨ D.unitsOfPeriod d y = D.length (D.lift d y) := by
  rcases D.unitsCases d y with ht | ⟨_, hs⟩
  · exact .inr ht
  left
  rcases hw.matched (D.copies.index d y) with h | ⟨h, _⟩ | ⟨h, _⟩
  · rw [D.copyEntry d x y]
    exact shortColumn hw _ _ (h.symm ▸ hs)
  · rw [D.copyEntry d x y]
    exact shortColumn hw _ _ h
  · rw [symmetric hn x y he, D.copyEntry d y x]
    exact longRow hw _ _ h

private theorem parity (hw : W.Realized) (hd : D.Valid) (hr : D.ReturnBounds)
    (d : Fin D.R.copies) (ha : 0 < a) (hn : Numbered T i a k) :
    FoldLimits T i a k D.R.host D.R.copies := by
  obtain ⟨hg, levels⟩ := ratio hw hd hr d ha hn
  refine ⟨hr.positive, hr.rank, hg, ?_⟩
  cases hh : D.R.host with
  | triality | exceptional => trivial
  | evenA m =>
    intro x y hx hy
    rcases evenOrLength hw d hn x y (hx.trans hy.symm) with ev | ht
    · exact ev
    have hu := levels y 2 (by rw [hy, Nat.cast_ofNat])
    rw [hh, baseUnits] at hu
    have ho := hd.shape
    rw [hh] at ho
    have ht' := lengths hd (D.lift d y)
    rw [hd.order, ho.2.2] at ht'
    omega
  | oddA m =>
    have fixed (x : component i) (hx : scales T i x = a) : D.length (D.lift d x) = 1 := by
      have hu := levels x 1 (by rw [hx, Nat.cast_one, one_mul])
      rw [hh, baseUnits] at hu
      rcases D.unitsCases d x with ht | ⟨ht, _⟩ <;> omega
    intro x y hx hy
    change Even (entry T x y)
    rw [D.copyEntry d x y, hd.pairing, fixed y hy, Finset.sum_range_one,
      pow_zero, Equiv.Perm.one_apply]
    exact (hr.fixed m hh _ _ (fixed x hx) (fixed y hy)).mul_left _
  | orthogonal m =>
    intro x y hx hy
    rcases evenOrLength hw d hn x y (hx.trans hy.symm) with ev | ht
    · exact ev
    have hu := levels y 2 (by rw [hy, Nat.cast_ofNat])
    rw [hh, baseUnits, mul_one, ht] at hu
    change Even (entry T x y)
    rw [D.copyEntry d x y, hd.pairing, hu, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, Equiv.Perm.one_apply, pow_one]
    exact (hr.fork m hh _ _ hu).mul_left _

end Cycle
end DescentGeometry

/-- First-return bounds and simultaneous numbering force the scale ratio
and the same-level pairing restrictions, with the original relative index. -/
theorem descentFold : DescentFoldStatement := by
  intro F _ _ V A P p G B T W i D a k hw hd hr ha hn
  exact DescentGeometry.Cycle.parity hw hd hr ⟨0, hr.positive⟩ ha hn

end Langlands.Stabilization.Descent
