import Langlands.Endoscopy.GenericIntertwining.LiftScalar
import Langlands.Endoscopy.GenericIntertwining.RootInversionProof

/-! # Comparing the determinant and the two inversion products -/

namespace Langlands.Endoscopy.GenericIntertwining

namespace LiftScalar

universe u r t x d

variable {V : Type u} {R : Type r} {T : Type t} {X : Type x} {D : Type d}
  [AddCommGroup V] [DecidableEq V] [AddCommGroup R] [DecidableEq R]
  [AddCommGroup T] [AddCommGroup X] [AddCommGroup D]

theorem Path.inversion (P : Path V) (f : V → ℂˣ) (h : RootInversionProductStatement V ℂˣ) :
    (∏ β ∈ P.first, f β) * (∏ β ∈ P.second, f β) * (∏ β ∈ P.direct, f β)⁻¹ =
      ∏ β ∈ P.returning, f β * f (-β) :=
  h P.P₁ P.P₂ P.P₃ P.disj₁ P.disj₂ P.disj₃ P.w₁ P.w₂ P.maps₁ P.maps₂ f

/-- For both kinds of reduced root, the squared factor is the determinant
of the whole pinned class, including the double root if present. -/
theorem RankOne.square {det : D →+ Additive ℂˣ} {q : RankOne D} (h : q.Laws det) :
    q.factor ^ 2 = (det q.pinned).toMul := by
  cases q with
  | sl p b => exact h
  | su p s b c =>
    obtain ⟨hb, hb4, hc4, hs⟩ := h
    have hi : (b ^ 2)⁻¹ = b ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      rw [← sq, ← pow_mul]
      exact hb4
    rw [RankOne.factor, RankOne.pinned, mul_pow, ← pow_mul, inv_pow, hi, hb,
      show 2 * 2 = (4 : ℕ) by decide, hc4, one_mul, map_add det, map_add det,
      toMul_add, toMul_add, mul_assoc, ← sq, hs, mul_one]

namespace Compatible

variable {F : Factors V R D} {C : Comparison V T X D} (H : Compatible F C)
include H

/-- Summing the determinant weights over the exact fibres recovers the
cocharacter of the lift discrepancy. -/
theorem sum_weight : (∑ β ∈ F.dual.returning, C.weight β) = C.x := by
  apply C.inj
  rw [map_sum, H.lift]
  exact (Finset.sum_congr rfl H.weights).trans
    (Finset.sum_fiberwise_of_maps_to H.maps (fun α => α))

theorem epsilon_pairs : (∏ β ∈ F.dual.returning, F.epsilon β * F.epsilon (-β)) =
    (C.character C.x).toMul * (C.det (∑ β ∈ F.dual.returning, C.pinned β)).toMul := by
  calc
    _ = ∏ β ∈ F.dual.returning,
        (C.character (C.weight β)).toMul * (C.det (C.pinned β)).toMul := by
      apply Finset.prod_congr rfl
      intro β hβ
      rw [H.tate β hβ, H.split β hβ, toMul_add]
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← H.sum_weight, map_sum C.character, map_sum C.det, toMul_sum, toMul_sum]

theorem lambda_pairs :
    (∏ a ∈ F.reduced.returning, (F.rank a).factor * (F.rank (-a)).factor) =
      (C.det (∑ β ∈ F.dual.returning, C.pinned β)).toMul := by
  rw [H.decompose, map_sum, toMul_sum]
  apply Finset.prod_congr rfl
  intro a ha
  rw [H.even a ha, ← sq, RankOne.square (H.rank_laws a ha)]

omit H in
private theorem quotient {e₁ e₂ e l₁ l₂ l c : ℂˣ}
    (h : e₁ * e₂ * e⁻¹ = c * (l₁ * l₂ * l⁻¹)) :
    l₁⁻¹ * e₁ * (l₂⁻¹ * e₂) = l⁻¹ * e * c := by
  have h' : e₁ * e₂ = c * (l₁ * l₂ * l⁻¹) * e := by rw [← h, inv_mul_cancel_right]
  rw [mul_mul_mul_comm, h', ← mul_inv, ← mul_assoc (l₁ * l₂)⁻¹, mul_left_comm _ c,
    inv_mul_cancel_left]
  ac_rfl

theorem compare (hv : RootInversionProductStatement V ℂˣ)
    (hr : RootInversionProductStatement R ℂˣ) :
    F.first * F.second = F.direct * (C.character C.x).toMul := by
  apply quotient
  rw [F.dual.inversion F.epsilon hv, F.reduced.inversion (fun a => (F.rank a).factor) hr,
    H.epsilon_pairs, H.lambda_pairs]

end Compatible
end LiftScalar

theorem liftScalar : LiftScalarStatement := by
  intro V R T X D _ _ _ _ _ _ _ F C H
  exact H.compare (rootInversionProduct V ℂˣ) (rootInversionProduct R ℂˣ)

end Langlands.Endoscopy.GenericIntertwining
