import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Scalar cancellation for a pair of character segments

The rectangular products of reciprocals of singleton L-factors in the
normalization reduce to two boundary products. The denominator boundary
uses arguments in the open right half-plane when the endpoints are unseparated.
-/

open scoped BigOperators

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The boundary of reciprocal L-factors corresponding to the unnormalized
pole factor in Mœglin–Waldspurger, §I.7, printed p. 625. -/
noncomputable def segmentPairRegularizer (D : ℂ → ℂ) (r s : ℕ) (u : ℂ) : ℂ :=
  ∏ i ∈ Finset.range (min r s + 1), D (u - ((r : ℂ) + (s : ℂ)) / 2 + (i : ℂ))

/-- The denominator boundary that remains in the normalized block swap. -/
noncomputable def segmentPairReducedDenominator (D : ℂ → ℂ) (r s : ℕ) (u : ℂ) : ℂ :=
  ∏ i ∈ Finset.range (min r s + 1),
    D (u - ((r : ℂ) + (s : ℂ)) / 2 + ((max r s + 1 + i : ℕ) : ℂ))

/-- Cross multiplication of the two rectangular products with the two
boundary products in the character calculation. -/
def DiscreteSeriesSegmentPairScalarCancellationStatement : Prop :=
  ∀ (M : Type) [CommMonoid M] (f : ℕ → M) (r s : ℕ),
    (∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (s + 1), f (i + j)) *
        (∏ i ∈ Finset.range (min r s + 1), f (max r s + 1 + i)) =
      (∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (s + 1), f (i + j + 1)) *
        (∏ i ∈ Finset.range (min r s + 1), f i)

private theorem segmentPairScalarCancellation_of_le {M : Type} [CommMonoid M]
    (f : ℕ → M) (r s : ℕ) :
    (∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (s + 1), f (i + j)) *
        (∏ i ∈ Finset.range (r + 1), f (s + 1 + i)) =
      (∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (s + 1), f (i + j + 1)) *
        (∏ i ∈ Finset.range (r + 1), f i) := by
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.add_comm (s + 1) i]
  simpa only [Nat.add_zero, Nat.add_assoc] using
    (Finset.prod_range_succ (fun j => f (i + j)) (s + 1)).symm.trans
      (Finset.prod_range_succ' (fun j => f (i + j)) (s + 1))

theorem discreteSeriesSegmentPairScalarCancellation :
    DiscreteSeriesSegmentPairScalarCancellationStatement := by
  intro M _ f r s
  rcases le_total r s with h | h
  · simpa only [min_eq_left h, max_eq_right h] using segmentPairScalarCancellation_of_le f r s
  · rw [min_eq_right h, max_eq_left h]
    rw [Finset.prod_comm (f := fun i j => f (i + j)),
      Finset.prod_comm (f := fun i j => f (i + j + 1))]
    simpa only [Nat.add_comm] using segmentPairScalarCancellation_of_le f s r

/-- The boundary denominator is nonzero at unseparated endpoints for a
reciprocal L-factor that is nonzero on the open right half-plane. -/
theorem segmentPairReducedDenominator_ne_zero
    (D : ℂ → ℂ) (hD : ∀ z, 0 < z.re → D z ≠ 0) (r s : ℕ) (x y : ℂ)
    (hsep : ¬ SegmentEndpointsSeparated (x.re - (r : ℝ) / 2) (x.re + (r : ℝ) / 2)
      (y.re - (s : ℝ) / 2) (y.re + (s : ℝ) / 2)) :
    segmentPairReducedDenominator D r s (x - y) ≠ 0 := by
  have hr : (r : ℝ) ≤ ((max r s : ℕ) : ℝ) := by exact_mod_cast le_max_left r s
  have hs : (s : ℝ) ≤ ((max r s : ℕ) : ℝ) := by exact_mod_cast le_max_right r s
  have hgap : -1 < x.re - y.re - ((r : ℝ) + (s : ℝ)) / 2 + ((max r s : ℕ) : ℝ) := by
    by_contra! h
    exact hsep (Or.inr ⟨by linarith, by linarith⟩)
  unfold segmentPairReducedDenominator
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply hD
  simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.sub_re, Complex.div_ofNat_re,
    Complex.natCast_re, Complex.one_re]
  linarith [Nat.cast_nonneg (α := ℝ) i]

end Langlands.NormalizedIntertwining.Archimedean
