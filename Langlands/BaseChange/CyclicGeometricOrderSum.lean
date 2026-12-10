import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! # The root-of-unity sum over row orders -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Finset PowerSeries

private theorem cyclicGeometricSeries {r : ℕ} (hr : 0 < r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    (∏ i : Fin r, mk (fun n => (ζ ^ i.val) ^ n)) =
      mk (fun n => if r ∣ n then (1 : ℂ) else 0) := by
  classical
  let : NeZero r := ⟨hr.ne'⟩
  let G : Fin r → ℂ⟦X⟧ := fun i => mk (fun n => (ζ ^ i.val) ^ n)
  let L : Fin r → ℂ⟦X⟧ := fun i => 1 - C (ζ ^ i.val) * X
  let H : ℂ⟦X⟧ := mk (fun n => if r ∣ n then 1 else 0)
  have hC : IsPrimitiveRoot (C ζ) r := hζ.map_of_injective C_injective
  have hfactor : ∏ i : Fin r, L i = 1 - X ^ r := by
    have h := hC.pow_sub_pow_eq_prod_sub_mul 1 X hr
    rw [one_pow] at h
    rw [h]
    refine prod_nbij (fun i : Fin r => C (ζ ^ i.val)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      rw [Polynomial.mem_nthRootsFinset hr, ← map_pow, ← pow_mul]
      rw [(hζ.pow_eq_one_iff_dvd (i.val * r)).mpr (dvd_mul_left r i.val), map_one]
    · intro i _ j _ hij
      exact Fin.ext (hζ.pow_inj i.isLt j.isLt (C_injective hij))
    · intro z hz
      obtain ⟨i, hi, he⟩ := hC.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hr _).mp hz)
      exact ⟨⟨i, hi⟩, mem_univ _, (map_pow C ζ i).trans he⟩
  have hrow (i : Fin r) : G i * L i = 1 := by
    have h := congrArg (rescale (ζ ^ i.val)) (mk_one_mul_one_sub_eq_one ℂ)
    simpa [G, L, rescale_mk, rescale_X] using h
  have hG : (∏ i, G i) * (1 - X ^ r) = 1 := by
    rw [← hfactor, ← prod_mul_distrib]
    simp only [hrow, prod_const_one]
  have hH : H * (1 - X ^ r) = 1 := by
    ext n
    simp only [H, mul_sub, mul_one, map_sub, coeff_mk, coeff_mul_X_pow', coeff_one]
    by_cases hn : r ≤ n
    · have hdiv : r ∣ n - r ↔ r ∣ n := by
        constructor
        · intro h
          simpa only [Nat.sub_add_cancel hn] using Nat.dvd_add h (dvd_refl r)
        · exact fun h => Nat.dvd_sub h (dvd_refl r)
      simp only [ite_eq_left hn, hdiv, sub_self, ite_eq_right (by omega : n ≠ 0)]
    · have hdiv : r ∣ n ↔ n = 0 :=
        ⟨fun h => by by_contra hn₀; exact hn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀) h),
          fun h => h ▸ dvd_zero r⟩
      simp only [ite_eq_right hn, sub_zero, hdiv]
  change (∏ i, G i) = H
  calc
    (∏ i, G i) = (∏ i, G i) * (H * (1 - X ^ r)) := by rw [hH, mul_one]
    _ = ((∏ i, G i) * (1 - X ^ r)) * H := by ring
    _ = H := by rw [hG, one_mul]

/-- The product of cyclic geometric-series coefficients summed over nonnegative orders
with total `N` is the indicator that `N` is divisible by the cycle length. -/
def CyclicGeometricOrderSumStatement : Prop :=
  ∀ {r : ℕ}, 0 < r → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ r → ∀ N : ℕ,
    (∑ d ∈ (univ : Finset (Fin r → Fin (N + 1))).filter
        (fun d => (∑ i, (d i).val) = N), ∏ i : Fin r, (ζ ^ i.val) ^ (d i).val) =
      if r ∣ N then 1 else 0

theorem cyclicGeometricOrderSum : CyclicGeometricOrderSumStatement := by
  classical
  intro r hr ζ hζ N
  have hc := congrArg (coeff N) (cyclicGeometricSeries hr hζ)
  rw [coeff_prod, coeff_mk] at hc
  simp_rw [coeff_mk] at hc
  rw [← hc]
  let f (d : Fin r → Fin (N + 1)) : Fin r →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (d i).val)
  refine sum_nbij f ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    simpa [f] using (mem_filter.mp hd).2
  · intro d _ e _ h
    exact funext fun i => Fin.ext (congrArg (fun x : Fin r →₀ ℕ => x i) h)
  · intro g hg
    have hsum : ∑ i, g i = N := (mem_finsuppAntidiag.mp hg).1
    let d (i : Fin r) : Fin (N + 1) :=
      ⟨g i, Nat.lt_succ_of_le ((single_le_sum (fun j _ => Nat.zero_le (g j))
        (mem_univ i)).trans_eq hsum)⟩
    exact ⟨d, mem_filter.mpr ⟨mem_univ _, hsum⟩, Finsupp.ext fun _ => rfl⟩

end Langlands.BaseChange
