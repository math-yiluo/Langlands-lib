import Langlands.Endoscopy.Real.RealEllipticCrossStatement

/-! # Factoring the elliptic denominator by the signs of the planes -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticCohomology EllipticDiscriminant EllipticConnected
open EllipticDenominator (product)

namespace EllipticCross

variable {m : ℕ}

private theorem prod_orbit_pairs (f : Orbits m → ℂ) (hd : ∀ i, f (.inr i) = 1) :
    (∏ o, f o) = ∏ p : Increasing m, f (.inl (.inl p)) * f (.inl (.inr p)) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Finset.prod_mul_distrib]
  simp only [hd, Finset.prod_const_one, mul_one]

/-- Combine the two orientations of each pair, omitting the trivial diagonal. -/
private theorem prod_square_pairs (f : Fin m → Fin m → ℂ) (hd : ∀ i, f i i = 1) :
    (∏ i, ∏ j, f i j) = ∏ p : Increasing m, f p.val.1 p.val.2 * f p.val.2 p.val.1 := by
  rw [← Fintype.prod_prod_type' f, ← Equiv.prod_comp (square m)]
  exact prod_orbit_pairs _ hd

/-- The complementary orbits occur in pairs of roots, one of each kind. -/
private theorem split_denominator (r : PairSigns m) (a : Points m) :
    product a = denominator (values r a) * ∏ p : Increasing m,
      if r (some p.val.1) ≠ r (some p.val.2) then
        (1 - (a (some p.val.2) / a (some p.val.1)).val) *
        (1 - ((a (some p.val.1) * a (some p.val.2))⁻¹).val)
      else 1 := by
  let same := fun o : Orbits m => r (some (square m o).1) = r (some (square m o).2)
  rw [← denominator_orbitValue, denominator, ← Finset.prod_filter_mul_prod_filter_not _ same,
    Finset.prod_subtype (p := same) _ (by simp), Finset.prod_filter]
  refine congrArg (denominator (values r a) * ·) ?_
  rw [prod_orbit_pairs _ (fun i => ite_eq_right (not_not.mpr (show same (.inr i) from rfl)))]
  refine Finset.prod_congr rfl fun p _ => ?_
  rcases p with ⟨⟨i, j⟩, _⟩
  change (if r (some i) ≠ r (some j) then 1 - (a (some j) / a (some i)).val else 1) *
    (if r (some j) ≠ r (some i) then 1 - ((a (some i) * a (some j))⁻¹).val else 1) = _
  by_cases h : r (some i) = r (some j)
  · simp [h]
  · simp [h, Ne.symm h]

private theorem monomial_pairs (r : PairSigns m) (a : Points m) :
    (monomial r a).val = ∏ p : Increasing m,
      if r (some p.val.1) ≠ r (some p.val.2) then (a (some p.val.1)).val else 1 := by
  rw [monomial, Fintype.prod_option, show shift r none = 0 from rfl, pow_zero, one_mul,
    Units.coe_prod]
  trans ∏ i : Fin m, ∏ j : Fin m,
    if i < j ∧ r (some i) ≠ r (some j) then (a (some i)).val else 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.val_pow_eq_pow_val, ← Finset.prod_filter, Finset.prod_const]
    rfl
  · rw [prod_square_pairs _ (by simp)]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [p.property, p.property.not_gt]

/-- When the negative plane is earlier, the sign reverses the trace difference. -/
private theorem cross_pairs (r : PairSigns m) (a : Points m) :
    crossProduct r a = ∏ p : Increasing m,
      if r (some p.val.1) ≠ r (some p.val.2) then tracePair a p.val.1 - tracePair a p.val.2
      else 1 := by
  simp only [crossProduct, orderSign, ← Finset.prod_mul_distrib]
  rw [prod_square_pairs _ (by simp)]
  refine Finset.prod_congr rfl fun p _ => ?_
  rcases Int.units_eq_one_or (r (some p.val.1)) with hi | hi <;>
    rcases Int.units_eq_one_or (r (some p.val.2)) with hj | hj <;>
    simp [hi, hj, p.property, p.property.not_gt, neg_sub]

end EllipticCross

open EllipticCross

/-- The shift converts the opposite-sign root factors into the signed trace resultant. -/
theorem realEllipticCross : RealEllipticCrossStatement := by
  intro m r a
  rw [split_denominator, monomial_pairs, cross_pairs, mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (denominator (values r a) * ·) (Finset.prod_congr rfl fun p _ => ?_)
  split
  · exact pair_identity _ _
  · exact one_mul _

end Langlands.Endoscopy.Real
