import Langlands.Covering.BrylinskiDeligne.FullSteinbergGroup
import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneUniversalProof
import Langlands.GroupTheory.UniversalCentralExtension
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.IsPerfect
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Langlands.Covering.BrylinskiDeligne.HigherRankSteinbergCentralKernel

/-!
# Lifting root families through central extensions

Steinberg's proof of his Theorem 10 (*Lectures on Chevalley Groups*, AMS 2016, Chapter 7,
printed pp. 50–51) lifts the root elements of a group to a central extension by commutators:
if `q : H →* G` is a central extension and `x : ι → F → G` is a family of root elements, choose a
unit `a` with `a² ≠ 1` and put

  `x̃_α(t) = ⁅s(h_α(a)), s(x_α((a² − 1)⁻¹ t))⁆`

for an arbitrary set-theoretic section `s` of `q`. This module develops the parts of that
argument that only use the relations of the family `x` in `G`:

* `SteinbergPresentationData.conj_torusWord_of_rankOne`, `conj_weylWord_of_rankOne`,
  `conj_weylWord_opposite_of_rankOne`, `conj_weylWord_torusWord_of_rankOne`: the rank-one
  conjugation formulas for a family satisfying (A) and (B′), and with (C) for the conjugate of a
  torus word.
* `SteinbergPresentationData.centralRootLift`: the commutator lift `x̃`;
  `map_centralRootLift`: it lifts `x`; `commutatorElement_eq_centralRootLift`: it does not depend
  on the section (step (2) of the proof); `conj_centralRootLift`: conjugation by any element of
  `H` whose image normalizes the data acts on the lifts as in `G` (steps (4) and (4′)).
* `centralRootLift_add`: if any two lifts of root elements of the same root commute, the lifts
  are additive (step (7)); `satisfiesRankOne_centralRootLift`: additive lifts satisfy (B′)
  (step (9)).
* `commute_of_sq_scaling`: the rank-one argument of step (6c), with the field parameters
  provided by `exists_sq_parameters`.
* `FullSteinbergGroup.isPerfect`: the full Steinberg group is perfect as soon as some unit has
  square different from `1` (Chapter 7, proof of Theorem 10, step (3)).
-/

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupTheory
open scoped commutatorElement

variable {ι : Type*} {F : Type*} [Field F]

/-! ### Perfectness -/

/-- The full Steinberg group is perfect when some unit has square different from `1`: it is a
quotient of the Steinberg group of the rank-one branch, which is perfect. -/
theorem FullSteinbergGroup.isPerfect (D : SteinbergPresentationData ι) (a : Fˣ)
    (ha : (a : F) ^ 2 ≠ 1) : Group.IsPerfect (FullSteinbergGroup F D) :=
  haveI := SteinbergGroup.isPerfect_of_rankOne (D.withRank .one) rfl a ha
  Group.IsPerfect.ofSurjective (FullSteinbergGroup.ofSteinberg_surjective D .one)

namespace SteinbergPresentationData

variable (D : SteinbergPresentationData ι) {G : Type*} [Group G] {x : ι → F → G}

/-! ### Rank-one conjugation formulas for families -/

section RankOne

variable (hx : (D.withRank .one).SatisfiesSteinbergRelations x)
include hx

private theorem evaluate_weylWord (α : ι) (a : Fˣ) :
    SteinbergGroup.evaluate (D.withRank .one) x hx (SteinbergGroup.weylWord _ α a) =
      D.weylWord x α a := by
  rw [SteinbergGroup.weylWord, map_weylWord]
  simp only [SteinbergGroup.evaluate_rootGenerator]
  rfl

private theorem evaluate_torusWord (α : ι) (a : Fˣ) :
    SteinbergGroup.evaluate (D.withRank .one) x hx (SteinbergGroup.torusWord _ α a) =
      D.torusWord x α a := by
  rw [SteinbergGroup.torusWord, map_torusWord]
  simp only [SteinbergGroup.evaluate_rootGenerator]
  rfl

private theorem evaluate_conj (g h : SteinbergGroup F (D.withRank .one)) :
    SteinbergGroup.evaluate (D.withRank .one) x hx (MulAut.conj g h) =
      MulAut.conj (SteinbergGroup.evaluate (D.withRank .one) x hx g)
        (SteinbergGroup.evaluate (D.withRank .one) x hx h) := by
  simp only [MulAut.conj_apply, map_mul, map_inv]

/-- Root additivity: the root element at `0` is trivial. -/
theorem family_zero (α : ι) : x α 0 = 1 := by
  apply mul_left_cancel (a := x α 0)
  rw [hx.1, add_zero, mul_one]

/-- Root additivity: negating the parameter inverts the root element. -/
theorem family_neg (α : ι) (t : F) : x α (-t) = (x α t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [hx.1, neg_add_cancel, D.family_zero hx]

/-- A Weyl word conjugates `x_α(t)` to `x_{−α}(−a⁻² t)` (relation (B′)). -/
theorem conj_weylWord_of_rankOne (α : ι) (a : Fˣ) (t : F) :
    MulAut.conj (D.weylWord x α a) (x α t) =
      x (D.opposite α) (-((a : F) ^ 2)⁻¹ * t) := by
  have h := congrArg (SteinbergGroup.evaluate (D.withRank .one) x hx)
    (SteinbergGroup.conj_weylWord_rootGenerator (D.withRank .one) rfl α a t)
  rwa [evaluate_conj, evaluate_weylWord, SteinbergGroup.evaluate_rootGenerator,
    SteinbergGroup.evaluate_rootGenerator] at h

/-- A Weyl word conjugates `x_{−α}(t)` to `x_α(−a² t)`. -/
theorem conj_weylWord_opposite_of_rankOne (α : ι) (a : Fˣ) (t : F) :
    MulAut.conj (D.weylWord x α a) (x (D.opposite α) t) = x α (-((a : F) ^ 2) * t) := by
  have h := congrArg (SteinbergGroup.evaluate (D.withRank .one) x hx)
    (SteinbergGroup.conj_weylWord_opposite_rootGenerator (D.withRank .one) rfl α a t)
  rwa [evaluate_conj, evaluate_weylWord, SteinbergGroup.evaluate_rootGenerator,
    SteinbergGroup.evaluate_rootGenerator] at h

/-- A torus word `h_α(a)` conjugates `x_α(t)` to `x_α(a² t)`. -/
theorem conj_torusWord_of_rankOne (α : ι) (a : Fˣ) (t : F) :
    MulAut.conj (D.torusWord x α a) (x α t) = x α ((a : F) ^ 2 * t) := by
  have h := congrArg (SteinbergGroup.evaluate (D.withRank .one) x hx)
    (SteinbergGroup.conj_torusWord_rootGenerator (D.withRank .one) rfl α a t)
  rwa [evaluate_conj, evaluate_torusWord, SteinbergGroup.evaluate_rootGenerator,
    SteinbergGroup.evaluate_rootGenerator] at h

/-- The commutator of `h_α(a)` and `x_α(t)` is `x_α((a² − 1) t)`. -/
theorem commutator_torusWord_of_rankOne (α : ι) (a : Fˣ) (t : F) :
    ⁅D.torusWord x α a, x α t⁆ = x α (((a : F) ^ 2 - 1) * t) := by
  rw [commutatorElement_def, ← MulAut.conj_apply, D.conj_torusWord_of_rankOne hx,
    ← D.family_neg hx, hx.1]
  congr 1
  ring

/-- A Weyl word conjugates a Weyl word of the same root to a Weyl word of the opposite root. -/
theorem conj_weylWord_weylWord_of_rankOne (α : ι) (a b : Fˣ) :
    MulAut.conj (D.weylWord x α a) (D.weylWord x α b) =
      D.weylWord x (D.opposite α) (-(a ^ 2)⁻¹ * b) := by
  have hc : ((-(a ^ 2)⁻¹ * b : Fˣ) : F) = -((a : F) ^ 2)⁻¹ * b := by push_cast; ring
  have hd : -(-((a : F) ^ 2)⁻¹ * (b : F))⁻¹ = -((a : F) ^ 2) * -(b : F)⁻¹ := by
    have ha0 := a.ne_zero
    have hb0 := b.ne_zero
    field_simp
  have hw : D.weylWord x α b = x α b * x (D.opposite α) (-(b : F)⁻¹) * x α b := rfl
  rw [hw, map_mul, map_mul, D.conj_weylWord_of_rankOne hx,
    D.conj_weylWord_opposite_of_rankOne hx, weylWord, D.opposite_involutive α, hc, hd]

/-- The product `w_α(a) w_α(b)` is the torus word `h_α(a) h_α(−b)⁻¹`. -/
theorem weylWord_mul_weylWord_of_rankOne (α : ι) (a b : Fˣ) :
    D.weylWord x α a * D.weylWord x α b = D.torusWord x α a * (D.torusWord x α (-b))⁻¹ := by
  rw [torusWord, torusWord, mul_inv_rev, mul_assoc, mul_inv_cancel_left,
    ← D.weylWord_neg_of_additive x hx.1 α (-b), neg_neg]

omit hx in
/-- Torus words of the same root commute, by (C). -/
theorem torusWord_commute_of_torus (hC : D.SatisfiesTorusRelations x) (α : ι) (a b : Fˣ) :
    Commute (D.torusWord x α a) (D.torusWord x α b) := by
  rw [Commute, SemiconjBy, hC, hC, mul_comm]

/-- With (C), a Weyl word conjugates the torus word `h_α(b)` to `h_{−α}(b)`. -/
theorem conj_weylWord_torusWord_of_rankOne (hC : D.SatisfiesTorusRelations x) (α : ι)
    (a b : Fˣ) :
    MulAut.conj (D.weylWord x α a) (D.torusWord x α b) = D.torusWord x (D.opposite α) b := by
  rw [torusWord, map_mul, D.conj_weylWord_weylWord_of_rankOne hx,
    D.conj_weylWord_weylWord_of_rankOne hx, D.weylWord_mul_weylWord_of_rankOne hx,
    mul_comm _ b, show -(-(a ^ 2)⁻¹ * -1 : Fˣ) = -(a ^ 2)⁻¹ by rw [mul_neg_one, neg_neg],
    ← hC, mul_inv_cancel_right]

end RankOne

/-! ### The commutator lifts -/

section CentralLift

variable {H : Type*} [Group H]

/-- Steinberg's lift `x̃_α(t) = ⁅s(h_α(a)), s(x_α((a² − 1)⁻¹ t))⁆` of a root element through a
set-theoretic section `s` (Chapter 7, proof of Theorem 10, step (3)). -/
def centralRootLift (x : ι → F → G) (s : G → H) (a : Fˣ) (α : ι) (t : F) : H :=
  ⁅s (D.torusWord x α a), s (x α (((a : F) ^ 2 - 1)⁻¹ * t))⁆

variable {q : H →* G} (hq : IsCentralExtension q) {s : G → H} (hs : ∀ g, q (s g) = g)
  {a : Fˣ} (ha : (a : F) ^ 2 ≠ 1)

include hs ha in
/-- The commutator lift lifts the root element. -/
theorem map_centralRootLift (hx : (D.withRank .one).SatisfiesSteinbergRelations x) (α : ι)
    (t : F) : q (D.centralRootLift x s a α t) = x α t := by
  rw [centralRootLift, map_commutatorElement, hs, hs, D.commutator_torusWord_of_rankOne hx,
    ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr ha), one_mul]

include hq hs in
/-- Commutators of arbitrary lifts of `h_α(a)` and of `x_α((a² − 1)⁻¹ t)` are the commutator
lift (Chapter 7, proof of Theorem 10, step (2)). -/
theorem commutatorElement_eq_centralRootLift {α : ι} {t : F} {e f : H}
    (he : q e = D.torusWord x α a) (hf : q f = x α (((a : F) ^ 2 - 1)⁻¹ * t)) :
    ⁅e, f⁆ = D.centralRootLift x s a α t :=
  hq.commutatorElement_eq_of_map_eq (he.trans (hs _).symm) (hf.trans (hs _).symm)

include hq hs in
/-- Conjugation by an element of `H` whose image carries `h_α(a)` to `h_β(a)` and `x_α(u)` to
`x_β(d u)` carries the lift of `x_α(t)` to the lift of `x_β(d t)` (Chapter 7, proof of
Theorem 10, steps (4) and (4′)). -/
theorem conj_centralRootLift (g : H) {α β : ι} {d : F}
    (hT : q g * D.torusWord x α a * (q g)⁻¹ = D.torusWord x β a)
    (hX : ∀ u, q g * x α u * (q g)⁻¹ = x β (d * u)) (t : F) :
    g * D.centralRootLift x s a α t * g⁻¹ = D.centralRootLift x s a β (d * t) := by
  rw [centralRootLift, conjugate_commutatorElement]
  apply D.commutatorElement_eq_centralRootLift hq hs
  · rw [map_mul, map_mul, map_inv, hs, hT]
  · rw [map_mul, map_mul, map_inv, hs, hX, mul_left_comm]

include hq hs ha in
/-- If any two lifts of root elements of `α` commute, the lifts of the root `α` are additive
(Chapter 7, proof of Theorem 10, step (7)). -/
theorem centralRootLift_add (hx : (D.withRank .one).SatisfiesSteinbergRelations x) (α : ι)
    (hcomm : ∀ (t u : F) (e f : H), q e = x α t → q f = x α u → Commute e f) (t u : F) :
    D.centralRootLift x s a α t * D.centralRootLift x s a α u =
      D.centralRootLift x s a α (t + u) := by
  let c : F := ((a : F) ^ 2 - 1)⁻¹
  let A := s (D.torusWord x α a)
  let B (z : F) := s (x α (c * z))
  have hmap : q (B t * B u) = x α (c * (t + u)) := by
    simp only [B, map_mul, hs, hx.1, mul_add]
  have hB : Commute (B t) (D.centralRootLift x s a α u) :=
    hcomm (c * t) u _ _ (hs _) (D.map_centralRootLift hs ha hx α u)
  have hsplit : D.centralRootLift x s a α (t + u) = ⁅A, B t * B u⁆ :=
    (D.commutatorElement_eq_centralRootLift hq hs (hs _) hmap).symm
  rw [hsplit, commutatorElement_mul_right_eq_mul_conj]
  change D.centralRootLift x s a α t * D.centralRootLift x s a α u =
    D.centralRootLift x s a α t * B t * D.centralRootLift x s a α u * (B t)⁻¹
  rw [mul_assoc (D.centralRootLift x s a α t), hB.eq, ← mul_assoc, mul_inv_cancel_right]

include hq hs ha in
/-- If the lifts are additive, they satisfy the rank-one relation (B′), because a Weyl word of
lifts lifts the Weyl word and conjugation acts on the lifts as in `G` (Chapter 7, proof of
Theorem 10, step (9)). -/
theorem satisfiesRankOne_centralRootLift (hx : (D.withRank .one).SatisfiesSteinbergRelations x)
    (hC : D.SatisfiesTorusRelations x)
    (hadd : ∀ α t u, D.centralRootLift x s a α t * D.centralRootLift x s a α u =
      D.centralRootLift x s a α (t + u)) :
    (D.withRank .one).SatisfiesSteinbergRelations (D.centralRootLift x s a) := by
  refine ⟨hadd, ?_⟩
  intro α b u
  let y := D.centralRootLift x s a
  have hw (c : Fˣ) : q (D.weylWord y α c) = D.weylWord x α c := by
    simp only [weylWord, map_mul, y, D.map_centralRootLift hs ha hx]
  have hneg : D.weylWord y α (-b) = (D.weylWord y α b)⁻¹ :=
    D.weylWord_neg_of_additive y hadd α b
  change D.weylWord y α b * y α u * D.weylWord y α (-b) = y (D.opposite α) _
  rw [hneg]
  have hconj := D.conj_centralRootLift (x := x) (a := a) hq hs (D.weylWord y α b) (α := α)
    (β := D.opposite α) (d := -((b : F) ^ 2)⁻¹)
    (by rw [hw, ← MulAut.conj_apply, D.conj_weylWord_torusWord_of_rankOne hx hC])
    (fun v => by rw [hw, ← MulAut.conj_apply, D.conj_weylWord_of_rankOne hx]) u
  rw [hconj, zpow_neg, zpow_two, sq]

end CentralLift

end SteinbergPresentationData

/-! ### Vanishing of central commutator pairings -/

section Scaling

variable {H : Type*} [Group H] {G : Type*} [Group G] {q : H →* G}

/-- The biadditive argument of step (6c) of Steinberg's proof: a biadditive function invariant
under simultaneous multiplication of both arguments by squares vanishes when `r² + v² = 1` and
`r² v² ≠ 1`. -/
theorem biadditive_eq_one_of_squares {E : Type*} [Group E] (f : F → F → E)
    (hleft : ∀ t u v, f (t + u) v = f t v * f u v)
    (hright : ∀ t u v, f t (u + v) = f t u * f t v)
    (hscale : ∀ (b : Fˣ) t u, f ((b : F) ^ 2 * t) ((b : F) ^ 2 * u) = f t u)
    (r s : Fˣ) (hsum : (r : F) ^ 2 + (s : F) ^ 2 = 1)
    (hprod : (r : F) ^ 2 * (s : F) ^ 2 ≠ 1) (t u : F) : f t u = 1 := by
  let v := (r : F) ^ 2
  let w := (s : F) ^ 2
  have hvw : v + w = 1 := hsum
  have h : ∀ z, f t ((v * w) * z) = f t z := by
    intro z
    calc
      _ = f ((v + w) * t) ((v * w) * z) := by rw [hvw, one_mul]
      _ = f (v * t) (v * (w * z)) * f (w * t) (w * (v * z)) := by
        rw [add_mul, hleft, ← mul_assoc w v, mul_comm w v, mul_assoc v w]
      _ = f t (w * z) * f t (v * z) := by rw [hscale r, hscale s]
      _ = f t z := by rw [← hright, ← add_mul, add_comm w v, hvw, one_mul]
  have hvanish (z : F) : f t ((1 - v * w) * z) = 1 := by
    have he := hright t ((v * w) * z) ((1 - v * w) * z)
    rw [← add_mul, add_comm (v * w), sub_add_cancel, one_mul, h] at he
    exact mul_left_cancel (he.symm.trans (mul_one _).symm)
  have hnz : 1 - v * w ≠ 0 := sub_ne_zero.mpr hprod.symm
  simpa only [← mul_assoc, mul_inv_cancel₀ hnz, one_mul] using
    hvanish ((1 - v * w)⁻¹ * u)

/-- Step (6c) of Steinberg's proof: two lifts of elements of an additive line `X` of `G` commute
when every unit `b` gives an element `T b` of `G` that scales `X` by `b²`, provided the field is
prime or admits parameters `r, v` with `r² + v² = 1` and `r² v² ≠ 1`. -/
theorem commute_of_sq_scaling (hq : IsCentralExtension q) (X : F → G)
    (hX : ∀ t u, X t * X u = X (t + u)) (T : Fˣ → G)
    (hT : ∀ (b : Fˣ) t, T b * X t * (T b)⁻¹ = X ((b : F) ^ 2 * t))
    (hField : (∀ t : F, ∃ n : ℕ, (n : F) = t) ∨
      ∃ r v : Fˣ, (r : F) ^ 2 + (v : F) ^ 2 = 1 ∧ (r : F) ^ 2 * (v : F) ^ 2 ≠ 1)
    {t u : F} {e f : H} (he : q e = X t) (hf : q f = X u) : Commute e f := by
  obtain ⟨s, hs⟩ := hq.1.hasRightInverse
  apply commutatorElement_eq_one_iff_commute.mp
  rcases hField with hNat | ⟨r, v, hsum, hprod⟩
  · have hzero : X 0 = 1 := by
      apply mul_left_cancel (a := X 0)
      rw [hX, add_zero, mul_one]
    have hpow (n : ℕ) : X (n : F) = (X 1) ^ n := by
      induction n with
      | zero => rw [Nat.cast_zero, pow_zero, hzero]
      | succ n ih => rw [Nat.cast_succ, ← hX, ih, pow_succ]
    obtain ⟨m, rfl⟩ := hNat t
    obtain ⟨n, rfl⟩ := hNat u
    calc
      _ = ⁅s (X 1) ^ m, s (X 1) ^ n⁆ := hq.commutatorElement_eq_of_map_eq
        (by rw [he, map_pow, hs]; exact hpow m)
        (by rw [hf, map_pow, hs]; exact hpow n)
      _ = 1 := (Commute.pow_pow_self (s (X 1)) m n).commutator_eq
  · let f (t u : F) := ⁅s (X t), s (X u)⁆
    have hcentr (t u : F) : f t u ∈ Subgroup.center H := by
      apply hq.2
      change q ⁅s (X t), s (X u)⁆ = 1
      rw [map_commutatorElement, hs, hs, commutatorElement_eq_one_iff_mul_comm, hX, hX, add_comm]
    have hmul (t u : F) : q (s (X (t + u))) = q (s (X t) * s (X u)) := by
      rw [map_mul, hs, hs, hs, hX]
    have hleft (t u z : F) : f (t + u) z = f t z * f u z := by
      change ⁅s (X (t + u)), s (X z)⁆ = f t z * f u z
      rw [hq.commutatorElement_eq_of_map_eq (hmul t u) rfl,
        commutatorElement_mul_left_eq_conj_mul]
      change s (X t) * f u z * (s (X t))⁻¹ * f t z = _
      rw [Subgroup.mem_center_iff.mp (hcentr u z) (s (X t)), mul_inv_cancel_right,
        Subgroup.mem_center_iff.mp (hcentr t z) (f u z)]
    have hright (t u z : F) : f t (u + z) = f t u * f t z := by
      change ⁅s (X t), s (X (u + z))⁆ = f t u * f t z
      rw [hq.commutatorElement_eq_of_map_eq rfl (hmul u z),
        commutatorElement_mul_right_eq_mul_conj]
      change f t u * s (X u) * f t z * (s (X u))⁻¹ = _
      rw [mul_assoc (f t u), Subgroup.mem_center_iff.mp (hcentr t z) (s (X u)),
        ← mul_assoc, mul_inv_cancel_right]
    have hscale (b : Fˣ) (t u : F) : f ((b : F) ^ 2 * t) ((b : F) ^ 2 * u) = f t u := by
      let A := s (T b)
      have hconj (z : F) : q (A * s (X z) * A⁻¹) = X ((b : F) ^ 2 * z) := by
        rw [map_mul, map_mul, map_inv, hs, hs, hT]
      calc
        _ = ⁅A * s (X t) * A⁻¹, A * s (X u) * A⁻¹⁆ :=
          hq.commutatorElement_eq_of_map_eq ((hs _).trans (hconj t).symm)
            ((hs _).trans (hconj u).symm)
        _ = A * f t u * A⁻¹ := (conjugate_commutatorElement _ _ _).symm
        _ = _ := by rw [Subgroup.mem_center_iff.mp (hcentr t u) A, mul_inv_cancel_right]
    exact (hq.commutatorElement_eq_of_map_eq (he.trans (hs _).symm)
      (hf.trans (hs _).symm)).trans
      (biadditive_eq_one_of_squares f hleft hright hscale r v hsum hprod t u)

end Scaling

/-! ### Field parameters -/

section FieldParameters

open Polynomial

/-- Over a field that is infinite or has more than four elements, for every exponent
`1 ≤ d ≤ 3` some unit has `d`-th power different from `1`. -/
theorem exists_unit_pow_ne_one (hSize : Infinite F ∨ 4 < Nat.card F) {d : ℕ} (hd0 : 0 < d)
    (hd : d ≤ 3) : ∃ v : Fˣ, (v : F) ^ d ≠ 1 := by
  let P : F[X] := X * (X ^ d - 1)
  have hP : P ≠ 0 := mul_ne_zero X_ne_zero (ne_of_apply_ne (eval (0 : F)) (by
    simp [zero_pow hd0.ne']))
  have hDegree : P.natDegree ≤ 4 := by
    refine (natDegree_mul_le).trans ?_
    have h1 : (X : F[X]).natDegree ≤ 1 := natDegree_X_le
    have h2 : (X ^ d - 1 : F[X]).natDegree ≤ d :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le d) (by simp))
    omega
  obtain ⟨v, hv⟩ := HigherRankSteinberg.exists_eval_ne_zero_of_card hP
    (hSize.imp_right fun h => hDegree.trans_lt h)
  have h : v ≠ 0 ∧ v ^ d - 1 ≠ 0 := by
    simpa only [P, eval_mul, eval_sub, eval_pow, eval_X, eval_one, mul_ne_zero_iff] using hv
  exact ⟨Units.mk0 v h.1, sub_ne_zero.mp h.2⟩

private theorem exists_square_parameters_char_two [CharP F 2]
    (hSize : Infinite F ∨ 6 < Nat.card F) :
    ∃ r s : Fˣ, (r : F) ^ 2 + (s : F) ^ 2 = 1 ∧ (r : F) ^ 2 * (s : F) ^ 2 ≠ 1 := by
  let P : F[X] := X * (1 - X) * (1 - X ^ 2 * (1 - X) ^ 2)
  have hP : P ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) ?_ <;>
      exact ne_of_apply_ne (eval (0 : F)) (by simp)
  have hDegree : P.natDegree ≤ 6 := by
    dsimp only [P]
    compute_degree!
  obtain ⟨a, ha⟩ := HigherRankSteinberg.exists_eval_ne_zero_of_card hP
    (hSize.imp_right fun h => hDegree.trans_lt h)
  have h : (a ≠ 0 ∧ 1 - a ≠ 0) ∧ 1 - a ^ 2 * (1 - a) ^ 2 ≠ 0 := by
    simpa only [P, eval_mul, eval_sub, eval_pow, eval_X, eval_one, mul_ne_zero_iff] using ha
  refine ⟨Units.mk0 a h.1.1, Units.mk0 (1 - a) h.1.2, ?_, (sub_ne_zero.mp h.2).symm⟩
  change a ^ 2 + (1 - a) ^ 2 = 1
  rw [← CharTwo.add_sq, add_sub_cancel, one_pow]

private theorem exists_square_parameters_char_ne_two (hTwo : (2 : F) ≠ 0)
    (hSize : Infinite F ∨ 13 < Nat.card F) :
    ∃ r s : Fˣ, (r : F) ^ 2 + (s : F) ^ 2 = 1 ∧ (r : F) ^ 2 * (s : F) ^ 2 ≠ 1 := by
  let P : F[X] := X * (1 + X ^ 2) * (1 - X ^ 2) *
    ((1 + X ^ 2) ^ 4 - (2 * X) ^ 2 * (1 - X ^ 2) ^ 2)
  have hP : P ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero ?_) ?_) ?_ <;>
      exact ne_of_apply_ne (eval (0 : F)) (by simp)
  have hDegree : P.natDegree ≤ 13 := by
    dsimp only [P]
    compute_degree!
  obtain ⟨a, ha⟩ := HigherRankSteinberg.exists_eval_ne_zero_of_card hP
    (hSize.imp_right fun h => hDegree.trans_lt h)
  let d := 1 + a ^ 2
  let m := 2 * a
  let n := 1 - a ^ 2
  have h : ((a ≠ 0 ∧ d ≠ 0) ∧ n ≠ 0) ∧ d ^ 4 - m ^ 2 * n ^ 2 ≠ 0 := by
    simpa only [P, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat,
      mul_ne_zero_iff, d, m, n] using ha
  obtain ⟨⟨⟨ha0, hd⟩, hn⟩, hprod⟩ := h
  refine ⟨Units.mk0 (m / d) (div_ne_zero (mul_ne_zero hTwo ha0) hd),
    Units.mk0 (n / d) (div_ne_zero hn hd), ?_, ?_⟩
  · change (m / d) ^ 2 + (n / d) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ hd), one_mul]
    dsimp only [m, n, d]
    ring
  · change (m / d) ^ 2 * (n / d) ^ 2 ≠ 1
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_add]
    exact fun he => hprod (sub_eq_zero.mpr (by
      simpa only [one_mul] using ((div_eq_iff (pow_ne_zero _ hd)).mp he).symm))

/-- The field parameters of step (6c) of Steinberg's proof: a field that is infinite, or finite
with more than four elements and not with nine elements, is either prime or has units `r, s`
with `r² + s² = 1` and `r² s² ≠ 1` (printed p. 51). -/
theorem exists_sq_parameters (hSize : Infinite F ∨ (4 < Nat.card F ∧ Nat.card F ≠ 9)) :
    (∀ t : F, ∃ n : ℕ, (n : F) = t) ∨
      ∃ r s : Fˣ, (r : F) ^ 2 + (s : F) ^ 2 = 1 ∧ (r : F) ^ 2 * (s : F) ^ 2 ≠ 1 := by
  rcases hSize with hInf | ⟨hFour, hNine⟩
  · right
    by_cases hTwo : (2 : F) = 0
    · have := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero hTwo
      exact exists_square_parameters_char_two (Or.inl hInf)
    · exact exists_square_parameters_char_ne_two hTwo (Or.inl hInf)
  · have hFinite : Finite F := Nat.finite_of_card_ne_zero (by omega)
    let : Fintype F := Fintype.ofFinite F
    obtain ⟨p, hpChar, d, hp, hCard⟩ := FiniteField.card' F
    have hCard' : Nat.card F = p ^ (d : ℕ) := by
      rwa [Nat.card_eq_fintype_card]
    by_cases hd : (d : ℕ) = 1
    · left
      have : NeZero p := ⟨hp.ne_zero⟩
      have hPrimeCard : Fintype.card F = p := by simpa only [hd, pow_one] using hCard
      intro t
      obtain ⟨z, hz⟩ := (ZMod.castHom_bijective F hPrimeCard).2 t
      exact ⟨z.val, by rw [← map_natCast (ZMod.castHom dvd_rfl F), ZMod.natCast_zmod_val, hz]⟩
    · right
      have hdTwo : 2 ≤ (d : ℕ) := by
        have := d.pos
        omega
      by_cases hpTwo : p = 2
      · subst p
        apply exists_square_parameters_char_two
        right
        have hdThree : 3 ≤ (d : ℕ) := by
          by_contra! h
          have hdEq : (d : ℕ) = 2 := by omega
          have hCardFour : Nat.card F = 4 :=
            hCard'.trans ((congrArg (2 ^ ·) hdEq).trans (by decide))
          exact hFour.not_ge hCardFour.le
        rw [hCard']
        exact (by decide : 6 < 2 ^ 3).trans_le (Nat.pow_le_pow_right (by decide) hdThree)
      · refine exists_square_parameters_char_ne_two (Ring.two_ne_zero ?_) (Or.inr ?_)
        · rwa [ringChar.eq F p]
        rw [hCard']
        by_cases hdThree : 3 ≤ (d : ℕ)
        · have hpThree : 3 ≤ p := by
            have := hp.two_le
            omega
          exact (by decide : 13 < 3 ^ 3).trans_le
            ((Nat.pow_le_pow_left hpThree _).trans
              (Nat.pow_le_pow_right hp.pos hdThree))
        · have hdEq : (d : ℕ) = 2 := by omega
          have hpFive : 5 ≤ p := by
            have hpThree : p ≠ 3 := by
              intro he
              rw [he, hdEq] at hCard'
              exact hNine hCard'
            have hpFour : p ≠ 4 := by
              intro he
              exact (by decide : ¬ Nat.Prime 4) (he ▸ hp)
            have := hp.two_le
            omega
          rw [hdEq]
          exact (by decide : 13 < 5 ^ 2).trans_le (Nat.pow_le_pow_left hpFive _)

end FieldParameters

end Langlands.Covering.BrylinskiDeligne
