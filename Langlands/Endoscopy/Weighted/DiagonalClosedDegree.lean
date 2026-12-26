import Langlands.Endoscopy.Weighted.DiagonalInertia
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Residue degrees at closed points of the diagonal pencil -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Langlands.Galois.FiniteField
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
  {n : ℕ} (P : DiagonalPencil k K n) (s : Bool) [NeZero n]
  (Q : Ideal (P.rationalPatch s)) [Q.IsMaximal]

/-- The degree over the ground field of the point on the quotient curve. -/
def closedDegree : ℕ := Module.finrank k (P.deckFixed s ⧸ Q.under (P.deckFixed s))

theorem closed_card : Nat.card (P.deckFixed s ⧸ Q.under (P.deckFixed s)) =
    Nat.card k ^ P.closedDegree s Q := by
  have : Finite (P.deckFixed s ⧸ Q.under (P.deckFixed s)) := (P.deckFrob_spec s Q).finite_quotient
  have : Module.Finite k (P.deckFixed s ⧸ Q.under (P.deckFixed s)) := Module.Finite.of_finite
  exact Module.natCard_eq_pow_finrank (K := k) (V := P.deckFixed s ⧸ Q.under (P.deckFixed s))

theorem closedDegree_pos : 0 < P.closedDegree s Q := by
  have : Finite (P.deckFixed s ⧸ Q.under (P.deckFixed s)) := (P.deckFrob_spec s Q).finite_quotient
  have : Module.Finite k (P.deckFixed s ⧸ Q.under (P.deckFixed s)) := Module.Finite.of_finite
  have := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := P.deckFixed s) Q
  unfold closedDegree
  exact Module.finrank_pos

theorem deckFrob_order : orderOf (P.deckFrob s Q) ∣ n :=
  (orderOf_dvd_natCard _).trans P.primitive.card_rootsOfUnity.dvd

private theorem degree_dvd (k l : Type u) [Field k] [Finite k] [Field l] [Finite l]
    [Algebra k l] {A G : Type*} [Group G] [MulAction G A] (r : A → l)
    (hr : Function.Surjective r) (ξ : G) (d : ℕ)
    (h : ∀ x, r (ξ • x) = r x ^ (Nat.card k ^ d)) :
    Module.finrank k l ∣ d * orderOf ξ := by
  let φ := arithmetic k l ^ d
  have hp (j : ℕ) (x : l) : (arithmetic k l ^ j) x = x ^ (Nat.card k ^ j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, arithmetic_apply, ih, ← pow_mul, pow_succ]
  have hφ (x : A) : φ (r x) = r (ξ • x) := (hp d _).trans (h x).symm
  have hi (i : ℕ) (x : A) : (φ ^ i) (r x) = r ((ξ ^ i) • x) := by
    induction i with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ i ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ih, hφ, mul_smul]
  rw [← arithmetic_order, orderOf_dvd_iff_pow_eq_one, pow_mul]
  apply AlgEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := hr y
  change (φ ^ orderOf ξ) (r x) = r x
  rw [hi, pow_orderOf_eq_one, one_smul]

/-- The degree of the covering point divides the quotient degree times the
order of the deck Frobenius. -/
theorem closed_finrank_dvd : Module.finrank k (P.rationalPatch s ⧸ Q) ∣
    P.closedDegree s Q * orderOf (P.deckFrob s Q) := by
  let := Ideal.Quotient.field Q
  have := P.finite_deck_residue s Q
  apply degree_dvd k (P.rationalPatch s ⧸ Q) (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective
    (P.deckFrob s Q) (P.closedDegree s Q)
  intro x
  rw [← P.closed_card s Q]
  exact (P.deckFrob_spec s Q).mk_apply x

/-- An extension of degree `n` above the lower residue field has room for the
upper residue field, with any specified ground field structure. -/
theorem exists_residue_embedding (L : Type v) [Field L] [Finite L] [Algebra k L]
    (hc : Nat.card L = Nat.card (P.deckFixed s ⧸ Q.under (P.deckFixed s)) ^ n) :
    Nonempty ((P.rationalPatch s ⧸ Q) →ₐ[k] L) := by
  let := Ideal.Quotient.field Q
  have hq : 1 < Nat.card k := by
    have : 0 < Nat.card k - 1 := by rw [← Nat.card_units]; exact Nat.card_pos
    omega
  have he : Module.finrank k L = P.closedDegree s Q * n := by
    apply Nat.pow_right_injective hq
    change Nat.card k ^ Module.finrank k L = Nat.card k ^ _
    rw [← Module.natCard_eq_pow_finrank, hc, P.closed_card, pow_mul]
  apply FiniteField.nonempty_algHom_of_finrank_dvd (F := k) (K := P.rationalPatch s ⧸ Q) (L := L)
  rw [he]
  exact (P.closed_finrank_dvd s Q).trans (Nat.mul_dvd_mul_left _ (P.deckFrob_order s Q))

end Langlands.Endoscopy.Weighted.DiagonalPencil
