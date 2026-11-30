import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneCentralityProof
import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneUniversalStatement
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-!
# Universality of the rank-one Steinberg projection: the proof

This file proves `SteinbergRankOneUniversalStatement`, the rank-one case of Steinberg,
*Lectures on Chevalley Groups* (AMS, 2016), Chapter 7, Theorem 10 (printed p. 49), for the
projection from the Steinberg group onto its torus-defect quotient. The proof shows three
things. The Steinberg group is perfect. In a central extension of the quotient, any two lifts
of root generators with the same root commute, as in step (6c) of Steinberg's proof (printed
p. 51). The commutator lifts of the root generators satisfy the defining relations of the
Steinberg group.
-/

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupTheory
open scoped commutatorElement

universe w u v

variable {F ι : Type*} [Field F] (D : SteinbergPresentationData ι)

namespace SteinbergGroup

private theorem commutator_torusWord_rootGenerator (hRank : D.rank = .one)
    (α : ι) (a : Fˣ) (t : F) :
    ⁅torusWord D α a, rootGenerator D α t⁆ =
      rootGenerator D α (((a : F) ^ 2 - 1) * t) := by
  change MulAut.conj (torusWord D α a) (rootGenerator D α t) *
    (rootGenerator D α t)⁻¹ = _
  rw [conj_torusWord_rootGenerator D hRank]
  apply mul_inv_eq_iff_eq_mul.mpr
  rw [(rootGenerator_satisfiesSteinbergRelations D).1 α, sub_mul, one_mul, sub_add_cancel]

/-- A torus element with nontrivial square expresses each rank-one root generator
as a commutator, so the Steinberg group is perfect. -/
theorem isPerfect_of_rankOne (hRank : D.rank = .one) (a : Fˣ)
    (ha : (a : F) ^ 2 ≠ 1) : Group.IsPerfect (SteinbergGroup F D) := by
  refine ⟨le_antisymm le_top ?_⟩
  rw [commutator_eq_closure, ← PresentedGroup.closure_range_of (D.steinbergRelations (F := F))]
  rw [Subgroup.closure_le]
  rintro g ⟨⟨α, t⟩, rfl⟩
  change rootGenerator D α t ∈ Subgroup.closure _
  apply Subgroup.subset_closure
  apply mem_commutatorSet_iff.mpr
  refine ⟨torusWord D α a, rootGenerator D α (((a : F) ^ 2 - 1)⁻¹ * t), ?_⟩
  rw [commutator_torusWord_rootGenerator D hRank, ← mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.mpr ha), one_mul]

end SteinbergGroup

namespace TorusDefectQuotient

private theorem conj_torusWord_rootGenerator (hRank : D.rank = .one)
    (α : ι) (a : Fˣ) (t : F) :
    MulAut.conj (torusWord D α a) (rootGenerator D α t) =
      rootGenerator D α ((a : F) ^ 2 * t) := by
  have he := SteinbergGroup.conj_torusWord_rootGenerator D hRank α a t
  rw [MulAut.conj_apply] at he ⊢
  simpa only [map_mul, map_inv, SteinbergPresentationData.map_torusWord,
    SteinbergGroup.toTorusDefectQuotient_rootGenerator] using
    congrArg (SteinbergGroup.toTorusDefectQuotient D) he

private theorem commutator_torusWord_rootGenerator (hRank : D.rank = .one)
    (α : ι) (a : Fˣ) (t : F) :
    ⁅torusWord D α a, rootGenerator D α t⁆ =
      rootGenerator D α (((a : F) ^ 2 - 1) * t) := by
  simpa only [map_commutatorElement, SteinbergPresentationData.map_torusWord,
    SteinbergGroup.toTorusDefectQuotient_rootGenerator] using
    congrArg (SteinbergGroup.toTorusDefectQuotient D)
      (SteinbergGroup.commutator_torusWord_rootGenerator D hRank α a t)

private theorem conj_weylWord_rootGenerator (hRank : D.rank = .one)
    (α : ι) (a : Fˣ) (t : F) :
    MulAut.conj (weylWord D α a) (rootGenerator D α t) =
      rootGenerator D (D.opposite α) (-((a : F) ^ 2)⁻¹ * t) := by
  have he := SteinbergGroup.conj_weylWord_rootGenerator D hRank α a t
  rw [MulAut.conj_apply] at he ⊢
  simpa only [map_mul, map_inv, SteinbergPresentationData.map_weylWord,
    SteinbergGroup.toTorusDefectQuotient_rootGenerator] using
    congrArg (SteinbergGroup.toTorusDefectQuotient D) he

private theorem conj_weylWord_opposite_rootGenerator (hRank : D.rank = .one)
    (α : ι) (a : Fˣ) (t : F) :
    MulAut.conj (weylWord D α a) (rootGenerator D (D.opposite α) t) =
      rootGenerator D α (-((a : F) ^ 2) * t) := by
  have he := SteinbergGroup.conj_weylWord_opposite_rootGenerator D hRank α a t
  rw [MulAut.conj_apply] at he ⊢
  simpa only [map_mul, map_inv, SteinbergPresentationData.map_weylWord,
    SteinbergGroup.toTorusDefectQuotient_rootGenerator] using
    congrArg (SteinbergGroup.toTorusDefectQuotient D) he

private theorem conj_weylWord_weylWord (hRank : D.rank = .one) (α : ι) (a b : Fˣ) :
    MulAut.conj (weylWord D α a) (weylWord D α b) =
      weylWord D (D.opposite α) (-(a ^ 2)⁻¹ * b) := by
  change MulAut.conj (weylWord D α a)
    (rootGenerator D α (b : F) * rootGenerator D (D.opposite α) (-(b : F)⁻¹) *
      rootGenerator D α (b : F)) = _
  rw [map_mul, map_mul, conj_weylWord_rootGenerator D hRank,
    conj_weylWord_opposite_rootGenerator D hRank]
  have hOpp := D.opposite_involutive α
  simp [SteinbergPresentationData.weylWord, hOpp, mul_comm]

private theorem conj_weylWord_torusWord (hRank : D.rank = .one) (α : ι) (a b : Fˣ) :
    MulAut.conj (weylWord D α a) (torusWord D α b) = torusWord D (D.opposite α) b := by
  let d : Fˣ := -(a ^ 2)⁻¹
  have hneg (β : ι) (c : Fˣ) :
      weylWord D β (-c) = (weylWord D β c)⁻¹ :=
    D.weylWord_neg_of_additive _ (rootGenerator_satisfiesSteinbergRelations D).1 β c
  calc
    _ = weylWord D (D.opposite α) (d * b) * (weylWord D (D.opposite α) d)⁻¹ := by
      change MulAut.conj (weylWord D α a) (weylWord D α b * weylWord D α (-1)) = _
      rw [map_mul, conj_weylWord_weylWord D hRank, conj_weylWord_weylWord D hRank]
      change _ * weylWord D (D.opposite α) (d * -1) = _
      rw [mul_neg_one, hneg]
    _ = torusWord D (D.opposite α) (d * b) * (torusWord D (D.opposite α) d)⁻¹ := by
      simp only [SteinbergPresentationData.torusWord, mul_inv_rev, mul_assoc,
        mul_inv_cancel_left]
    _ = _ := by
      have ht : torusWord D (D.opposite α) b * torusWord D (D.opposite α) d =
          torusWord D (D.opposite α) (b * d) :=
        rootGenerator_satisfiesTorusRelations D _ _ _
      rw [mul_comm d b, ← ht, mul_inv_cancel_right]

end TorusDefectQuotient

private theorem biadditive_eq_one_of_squares {E : Type*} [Group E] (f : F → F → E)
    (hleft : ∀ t u v, f (t + u) v = f t v * f u v)
    (hright : ∀ t u v, f t (u + v) = f t u * f t v)
    (hscale : ∀ (a : Fˣ) t u, f ((a : F) ^ 2 * t) ((a : F) ^ 2 * u) = f t u)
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

variable {E : Type*} [Group E] {q : E →* TorusDefectQuotient F D}
variable (hq : IsCentralExtension q) {s : TorusDefectQuotient F D → E}
variable (hs : ∀ g, q (s g) = g)

include hq hs

private theorem commutator_eq_one_of_projected_root_of_squares
    (hRank : D.rank = .one) (r v : Fˣ) (hsum : (r : F) ^ 2 + (v : F) ^ 2 = 1)
    (hprod : (r : F) ^ 2 * (v : F) ^ 2 ≠ 1)
    (α : ι) (t u : F) {x y : E}
    (hx : q x = TorusDefectQuotient.rootGenerator D α t)
    (hy : q y = TorusDefectQuotient.rootGenerator D α u) : ⁅x, y⁆ = 1 := by
  let X := TorusDefectQuotient.rootGenerator (F := F) D α
  let f (t u : F) := ⁅s (X t), s (X u)⁆
  have hadd (t u : F) : X t * X u = X (t + u) :=
    (TorusDefectQuotient.rootGenerator_satisfiesSteinbergRelations D).1 α t u
  have hcentr (t u : F) : f t u ∈ Subgroup.center E := by
    apply hq.2
    change q ⁅s (X t), s (X u)⁆ = 1
    rw [map_commutatorElement, hs, hs, commutatorElement_eq_one_iff_mul_comm,
      hadd, hadd, add_comm]
  have hmul (t u : F) : q (s (X (t + u))) = q (s (X t) * s (X u)) := by
    rw [map_mul, hs, hs, hs, hadd]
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
  have hscale (a : Fˣ) (t u : F) : f ((a : F) ^ 2 * t) ((a : F) ^ 2 * u) = f t u := by
    let A := s (TorusDefectQuotient.torusWord D α a)
    have hA : q A = TorusDefectQuotient.torusWord D α a := hs _
    have hconj (z : F) : q (A * s (X z) * A⁻¹) = X ((a : F) ^ 2 * z) := by
      rw [map_mul, map_mul, map_inv, hA, hs]
      exact TorusDefectQuotient.conj_torusWord_rootGenerator D hRank α a z
    calc
      _ = ⁅A * s (X t) * A⁻¹, A * s (X u) * A⁻¹⁆ :=
        hq.commutatorElement_eq_of_map_eq ((hs _).trans (hconj t).symm)
          ((hs _).trans (hconj u).symm)
      _ = A * f t u * A⁻¹ := (conjugate_commutatorElement _ _ _).symm
      _ = _ := by rw [Subgroup.mem_center_iff.mp (hcentr t u) A, mul_inv_cancel_right]
  exact (hq.commutatorElement_eq_of_map_eq (hx.trans (hs _).symm)
    (hy.trans (hs _).symm)).trans
    (biadditive_eq_one_of_squares f hleft hright hscale r v hsum hprod t u)

private theorem commutator_eq_one_of_projected_root_of_natCast
    (hNat : ∀ t : F, ∃ n : ℕ, (n : F) = t)
    (α : ι) (t u : F) {x y : E}
    (hx : q x = TorusDefectQuotient.rootGenerator D α t)
    (hy : q y = TorusDefectQuotient.rootGenerator D α u) : ⁅x, y⁆ = 1 := by
  let X := TorusDefectQuotient.rootGenerator (F := F) D α
  let e := s (X 1)
  have he : q e = X 1 := hs _
  have hadd (t u : F) : X t * X u = X (t + u) :=
    (TorusDefectQuotient.rootGenerator_satisfiesSteinbergRelations D).1 α t u
  have hpow (n : ℕ) : X (n : F) = (X 1) ^ n := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, pow_zero]
      apply mul_left_cancel (a := X 0)
      simpa only [zero_add, mul_one] using hadd 0 0
    | succ n ih => rw [Nat.cast_succ, ← hadd, ih, pow_succ]
  obtain ⟨m, rfl⟩ := hNat t
  obtain ⟨n, rfl⟩ := hNat u
  calc
    _ = ⁅e ^ m, e ^ n⁆ := hq.commutatorElement_eq_of_map_eq
      (by rw [hx, map_pow, he]; exact hpow m)
      (by rw [hy, map_pow, he]; exact hpow n)
    _ = 1 := (Commute.pow_pow_self e m n).commutator_eq

private theorem exists_lift_of_commuting_root_lifts
    (hRank : D.rank = .one) (a : Fˣ) (ha : (a : F) ^ 2 ≠ 1)
    (hcomm : ∀ (α : ι) (t u : F) (e f : E),
      q e = TorusDefectQuotient.rootGenerator D α t →
      q f = TorusDefectQuotient.rootGenerator D α u → Commute e f) :
    ∃ f : SteinbergGroup F D →* E, q.comp f = SteinbergGroup.toTorusDefectQuotient D := by
  let X := TorusDefectQuotient.rootGenerator (F := F) D
  let T := TorusDefectQuotient.torusWord (F := F) D
  let W := TorusDefectQuotient.weylWord (F := F) D
  let c := (a : F) ^ 2 - 1
  have hc : c ≠ 0 := sub_ne_zero.mpr ha
  let x (α : ι) (t : F) := ⁅s (T α a), s (X α (c⁻¹ * t))⁆
  have hx (α : ι) (t : F) : q (x α t) = X α t := by
    change q ⁅s (T α a), s (X α (c⁻¹ * t))⁆ = _
    rw [map_commutatorElement, hs, hs, TorusDefectQuotient.commutator_torusWord_rootGenerator D hRank]
    change X α (c * (c⁻¹ * t)) = X α t
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hadd (α : ι) (t u : F) : x α t * x α u = x α (t + u) := by
    let A := s (T α a)
    let B (z : F) := s (X α (c⁻¹ * z))
    have hmap : q (B t * B u) = q (B (t + u)) := by
      change q (s (X α (c⁻¹ * t)) * s (X α (c⁻¹ * u))) = q (s (X α (c⁻¹ * (t + u))))
      rw [map_mul, hs, hs, hs, mul_add]
      exact (TorusDefectQuotient.rootGenerator_satisfiesSteinbergRelations D).1 α _ _
    have hB : Commute (B t) (x α u) := hcomm α (c⁻¹ * t) u _ _ (hs _) (hx α u)
    change _ = ⁅A, B (t + u)⁆
    rw [hq.commutatorElement_eq_of_map_eq rfl hmap.symm, commutatorElement_mul_right_eq_mul_conj]
    change x α t * x α u = x α t * B t * x α u * (B t)⁻¹
    rw [mul_assoc (x α t), hB.eq, ← mul_assoc, mul_inv_cancel_right]
  have hw (α : ι) (b : Fˣ) : q (D.weylWord x α b) = W α b := by
    simp only [SteinbergPresentationData.weylWord, map_mul, hx, W, X]
  have hconj (α : ι) (b : Fˣ) (t : F) :
      D.weylWord x α b * x α t * (D.weylWord x α b)⁻¹ =
        x (D.opposite α) (-((b : F) ^ 2)⁻¹ * t) := by
    let w := D.weylWord x α b
    let d := -((b : F) ^ 2)⁻¹
    have hw' : q w = W α b := hw α b
    have htorus : q (w * s (T α a) * w⁻¹) = q (s (T (D.opposite α) a)) := by
      rw [map_mul, map_mul, map_inv, hw', hs, hs]
      exact TorusDefectQuotient.conj_weylWord_torusWord D hRank α b a
    have hroot : q (w * s (X α (c⁻¹ * t)) * w⁻¹) =
        q (s (X (D.opposite α) (c⁻¹ * (d * t)))) := by
      rw [map_mul, map_mul, map_inv, hw', hs, hs]
      change MulAut.conj (W α b) (X α (c⁻¹ * t)) = _
      rw [TorusDefectQuotient.conj_weylWord_rootGenerator D hRank, mul_left_comm d]
    change w * ⁅s (T α a), s (X α (c⁻¹ * t))⁆ * w⁻¹ = _
    rw [conjugate_commutatorElement]
    exact hq.commutatorElement_eq_of_map_eq htorus hroot
  have hRel : D.SatisfiesSteinbergRelations x := by
    refine ⟨hadd, ?_⟩
    rw [hRank]
    intro α b t
    rw [D.weylWord_neg_of_additive x hadd]
    simpa only [zpow_neg, zpow_ofNat] using hconj α b t
  refine ⟨SteinbergGroup.evaluate D x hRel, SteinbergGroup.hom_ext D ?_⟩
  intro α t
  simpa only [MonoidHom.comp_apply, SteinbergGroup.evaluate_rootGenerator,
    SteinbergGroup.toTorusDefectQuotient_rootGenerator] using hx α t

omit hq hs

private theorem isUniversalCentralExtension_of_parameters
    (hRank : D.rank = .one)
    (hRoots : ∃ α : ι, D.opposite α ≠ α ∧ ∀ β : ι, β = α ∨ β = D.opposite α)
    (a : Fˣ) (ha : (a : F) ^ 2 ≠ 1)
    (hField : (∀ t : F, ∃ n : ℕ, (n : F) = t) ∨
      ∃ r v : Fˣ, (r : F) ^ 2 + (v : F) ^ 2 = 1 ∧ (r : F) ^ 2 * (v : F) ^ 2 ≠ 1) :
    IsUniversalCentralExtension.{w} (SteinbergGroup.toTorusDefectQuotient (F := F) D) := by
  have := SteinbergGroup.isPerfect_of_rankOne D hRank a ha
  apply IsUniversalCentralExtension.of_exists_lift
  · exact ⟨SteinbergGroup.toTorusDefectQuotient_surjective D,
      steinbergRankOneCentrality F D hRank hRoots⟩
  · intro E _ q hq
    obtain ⟨s, hs⟩ := hq.1.hasRightInverse
    apply exists_lift_of_commuting_root_lifts D hq hs hRank a ha
    intro α t u x y hx hy
    apply commutatorElement_eq_one_iff_commute.mp
    rcases hField with hNat | ⟨r, v, hsum, hprod⟩
    · exact commutator_eq_one_of_projected_root_of_natCast D hq hs hNat α t u hx hy
    · exact commutator_eq_one_of_projected_root_of_squares D hq hs hRank r v hsum hprod α t u hx hy

section FieldParameters

open Polynomial

private theorem exists_eval_ne_zero_of_card_bound (P : F[X]) (hP : P ≠ 0)
    (hCard : Infinite F ∨ P.natDegree < Nat.card F) : ∃ t : F, P.eval t ≠ 0 := by
  by_contra! h
  apply hP
  rcases hCard with hInf | hCard
  · exact zero_of_eval_zero P h
  · have hFinite : Finite F := Nat.finite_of_card_ne_zero (by omega)
    let : Fintype F := Fintype.ofFinite F
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero P Function.injective_id h (by
      rwa [← Nat.card_eq_fintype_card])

private theorem exists_unit_sq_ne_one (hSize : Infinite F ∨ 4 < Nat.card F) :
    ∃ a : Fˣ, (a : F) ^ 2 ≠ 1 := by
  let P : F[X] := X * (X ^ 2 - 1)
  have hP : P ≠ 0 := mul_ne_zero X_ne_zero (ne_of_apply_ne (eval (0 : F)) (by simp))
  have hDegree : P.natDegree ≤ 3 := by
    dsimp only [P]
    compute_degree!
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_card_bound P hP
    (hSize.imp_right fun h => hDegree.trans_lt (by omega))
  have h : a ≠ 0 ∧ a ^ 2 - 1 ≠ 0 := by
    simpa only [P, eval_mul, eval_sub, eval_pow, eval_X, eval_one, mul_ne_zero_iff] using ha
  exact ⟨Units.mk0 a h.1, sub_ne_zero.mp h.2⟩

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
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_card_bound P hP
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
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_card_bound P hP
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

private theorem field_parameters (hSize : Infinite F ∨ (4 < Nat.card F ∧ Nat.card F ≠ 9)) :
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

/-- The abstract rank-one Steinberg projection is universal under the field-size
hypotheses of Steinberg's Theorem 10. -/
theorem steinbergRankOneUniversal : SteinbergRankOneUniversalStatement.{w, u, v} := by
  intro F _ ι D hRank hRoots hSize
  obtain ⟨a, ha⟩ := exists_unit_sq_ne_one (hSize.imp_right And.left)
  exact isUniversalCentralExtension_of_parameters D hRank hRoots a ha (field_parameters hSize)

end Langlands.Covering.BrylinskiDeligne
