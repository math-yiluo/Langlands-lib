import Langlands.Algebra.HarishChandra.PolynomialFormalInverse
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Formal conjugation in rank one -/

noncomputable section

namespace Langlands.Algebra.HarishChandra

open PowerSeries

variable {A : Type*} [CommRing A]

/-- A square root with a prescribed constant term exists when twice that
constant term is a unit. -/
theorem exists_squareRoot_arc (f : PowerSeries A) (a : A)
    (ha : constantCoeff f = a ^ 2) (hu : IsUnit (2 * a)) :
    ∃ r : PowerSeries A, constantCoeff r = a ∧ r ^ 2 = f := by
  let p (_ : Unit) : MvPolynomial Unit A := (MvPolynomial.C a + MvPolynomial.X ()) ^ 2
  let e : (Unit → A) ≃ₗ[A] (Unit → A) := LinearEquiv.smulOfUnit hu.unit
  have hp : ∀ x j, e x j =
      ∑ i, (p j).coeff (Finsupp.single i 1) * x i := by
    intro x j
    cases j
    classical
    have hne : (0 : Unit →₀ ℕ) ≠ Finsupp.single () 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    have h12 : (Finsupp.single () 2 : Unit →₀ ℕ) ≠ Finsupp.single () 1 := by
      simp
    have pe : p () = MvPolynomial.C (a ^ 2) +
        MvPolynomial.C (2 * a) * MvPolynomial.X () + MvPolynomial.X () ^ 2 := by
      simp only [p, map_pow, map_mul, map_ofNat]
      ring
    rw [Fintype.sum_unique, pe]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_C, ite_eq_right hne, ite_eq_right h12]
    change (↑hu.unit : A) * x () = _
    rw [hu.unit_spec, mul_one, zero_add, add_zero]
  have hy : ∀ j, coeff 0 f = (p j).coeff 0 := by
    intro j
    rw [coeff_zero_eq_constantCoeff_apply, ha, ← MvPolynomial.constantCoeff_eq]
    simp [p]
  obtain ⟨v, hv, -⟩ := existsUnique_eval₂_powerSeries_eq p e hp (fun _ => f) hy
  refine ⟨C a + v (), ?_, ?_⟩
  · simp [← coeff_zero_eq_constantCoeff_apply (v ()), hv.1]
  · simpa [p] using hv.2 ()

/-- An arc \(s h + b e + c f\) with regular Cartan constant term is obtained
from \(r h\) by first applying \(\exp(v\,\mathrm{ad}\,f)\) and then
\(\exp(u\,\mathrm{ad}\,e)\). The coordinate formulas use \([e,f]=h\)
and \([h,e]=2e\). -/
theorem exists_rankOne_arcs [Algebra ℚ A] (s b c : PowerSeries A)
    (hs : IsUnit (constantCoeff s)) (hb : constantCoeff b = 0)
    (hc : constantCoeff c = 0) :
    ∃ r u v : PowerSeries A,
      constantCoeff r = constantCoeff s ∧ constantCoeff u = 0 ∧ constantCoeff v = 0 ∧
      r ^ 2 = s ^ 2 + b * c ∧
      s = r + u * (2 * r * v) ∧
      b = -(2 * r * u) - u ^ 2 * (2 * r * v) ∧
      c = 2 * r * v := by
  have htwo : IsUnit (2 : A) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℚ) ≠ 0)).map (algebraMap ℚ A)
  have htwoP : IsUnit (2 : PowerSeries A) := by
    simpa only [map_ofNat] using htwo.map C
  obtain ⟨r, hr, hsq⟩ := exists_squareRoot_arc (s ^ 2 + b * c) (constantCoeff s)
    (by simp [hb, hc]) (htwo.mul hs)
  have hru : IsUnit r := isUnit_iff_constantCoeff.mpr (hr ▸ hs)
  have hr₂ : IsUnit (2 * r) := htwoP.mul hru
  have hsr : IsUnit (s + r) := by
    apply isUnit_iff_constantCoeff.mpr
    simpa [hr, two_mul] using htwo.mul hs
  let u := (-b) * (↑hsr.unit⁻¹ : PowerSeries A)
  let v := c * (↑hr₂.unit⁻¹ : PowerSeries A)
  have hu : (s + r) * u = -b := by
    calc
      (s + r) * u = -b * ((s + r) * (↑hsr.unit⁻¹ : PowerSeries A)) :=
        mul_left_comm _ _ _
      _ = -b := by
        have hi : (s + r) * (↑hsr.unit⁻¹ : PowerSeries A) = 1 := by
          simpa only [hsr.unit_spec] using Units.mul_inv hsr.unit
        rw [hi, mul_one]
  have hv : 2 * r * v = c := by
    calc
      2 * r * v = c * ((2 * r) * (↑hr₂.unit⁻¹ : PowerSeries A)) := mul_left_comm _ _ _
      _ = c := by
        have hi : (2 * r) * (↑hr₂.unit⁻¹ : PowerSeries A) = 1 := by
          simpa only [hr₂.unit_spec] using Units.mul_inv hr₂.unit
        rw [hi, mul_one]
  have he : s = r + u * c := by
    apply hsr.mul_left_cancel
    rw [mul_add, ← mul_assoc _ u, hu]
    linear_combination -hsq
  refine ⟨r, u, v, hr, ?_, ?_, hsq, ?_, ?_, hv.symm⟩
  · simp [u, hb]
  · simp [v, hc]
  · rw [hv]
    exact he
  · rw [hv]
    linear_combination hu - u * he

end Langlands.Algebra.HarishChandra
