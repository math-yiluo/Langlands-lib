import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Polynomial reconstruction from formal coefficients
-/

namespace Langlands.Algebra.HarishChandra.PolynomialArc

open MvPolynomial

variable {ι R A : Type*} [CommSemiring R] [CommSemiring A]

private theorem eval₂_monomial_scale (f : R →+* A) (x : ι → A) (a : A)
    (w : ι → ℕ) (m : ι →₀ ℕ) (c : R) :
    (monomial m c).eval₂ f (fun i => a ^ w i * x i) =
      a ^ Finsupp.weight w m * (monomial m c).eval₂ f x := by
  simp only [eval₂_monomial, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum,
    mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  simp only [Nat.mul_comm (w _) (_ : ℕ)]
  ac_rfl

/-- Evaluating a weighted homogeneous polynomial on scaled coordinates
multiplies its value by the scale to the weighted degree. -/
theorem eval₂_scale_of_isWeightedHomogeneous (f : R →+* A) (x : ι → A) (a : A)
    {w : ι → ℕ} {p : MvPolynomial ι R} {n : ℕ} (hp : p.IsWeightedHomogeneous w n) :
    p.eval₂ f (fun i => a ^ w i * x i) = a ^ n * p.eval₂ f x := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq => simp [eval₂_add, mul_add, ihp, ihq]
  | monomial m c hm => rw [eval₂_monomial_scale, hm]

/-- The polynomial endomorphism that scales variable `i` by `a ^ w i`. -/
noncomputable def scaleVariables (a : R) (w : ι → ℕ) :
    MvPolynomial ι R →+* MvPolynomial ι R :=
  eval₂Hom C fun i => C (a ^ w i) * X i

@[simp] theorem scaleVariables_C (a : R) (w : ι → ℕ) (c : R) :
    scaleVariables a w (C c) = C c :=
  eval₂Hom_C _ _ _

@[simp] theorem scaleVariables_X (a : R) (w : ι → ℕ) (i : ι) :
    scaleVariables a w (X i) = C (a ^ w i) * X i :=
  eval₂Hom_X' _ _ _

theorem coeff_scaleVariables (a : R) (w : ι → ℕ) (p : MvPolynomial ι R) (m : ι →₀ ℕ) :
    (scaleVariables a w p).coeff m = a ^ Finsupp.weight w m * p.coeff m := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    change ((monomial s c).eval₂ C (fun i => C (a ^ w i) * X i)).coeff m = _
    simp only [map_pow]
    rw [eval₂_monomial_scale, eval₂_eta, ← map_pow, coeff_C_mul]
    rw [coeff_monomial]
    split_ifs with h
    · subst s
      rfl
    · simp
  | add p q ihp ihq => simp [map_add, mul_add, ihp, ihq]

/-- Over a characteristic-zero domain, the eigenvalue for scaling by powers of
two determines the weight of each nonzero monomial. -/
theorem isWeightedHomogeneous_of_scaleVariables [IsDomain R] [CharZero R]
    {w : ι → ℕ} {p : MvPolynomial ι R} {n : ℕ}
    (hp : scaleVariables (2 : R) w p = C ((2 : R) ^ n) * p) :
    p.IsWeightedHomogeneous w n := by
  intro m hm
  have h := congrArg (fun q : MvPolynomial ι R => q.coeff m) hp
  change (scaleVariables (2 : R) w p).coeff m = (C ((2 : R) ^ n) * p).coeff m at h
  rw [coeff_scaleVariables, coeff_C_mul] at h
  apply Nat.pow_right_injective (a := 2) le_rfl
  apply Nat.cast_injective (R := R)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using mul_right_cancel₀ hm h

/-- Reconstruct a polynomial of total degree `d` from formal coefficients of
total weight `d` and transverse weight equal to their series index. -/
theorem exists_polynomial_of_weighted_coefficients
    (f : R →+* A) (x : ι → A) (w : ι → ℕ) (hw : ∀ i, w i ≤ 1) (d : ℕ)
    (F : PowerSeries A) (p : ℕ → MvPolynomial ι R)
    (hp : ∀ n, PowerSeries.coeff n F = (p n).eval₂ f x)
    (htotal : ∀ n, (p n).IsWeightedHomogeneous (fun _ => 1) d)
    (hweight : ∀ n, (p n).IsWeightedHomogeneous w n) :
    ∃ Q : MvPolynomial ι R, Q.IsWeightedHomogeneous (fun _ => 1) d ∧
      Q.eval₂ (PowerSeries.C.comp f)
        (fun i => (PowerSeries.X : PowerSeries A) ^ w i * PowerSeries.C (x i)) = F := by
  classical
  have vanish (n : ℕ) (hn : d < n) : p n = 0 := by
    ext m
    change (p n).coeff m = 0
    by_contra hm
    have hle : Finsupp.weight w m ≤ Finsupp.weight (fun _ => (1 : ℕ)) m := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (m i) (hw i)
    rw [hweight n hm, htotal n hm] at hle
    exact (Nat.not_le_of_lt hn) hle
  let g : MvPolynomial ι R →+* PowerSeries A :=
    eval₂Hom (PowerSeries.C.comp f)
      (fun i => (PowerSeries.X : PowerSeries A) ^ w i * PowerSeries.C (x i))
  have hg (n : ℕ) : g (p n) = PowerSeries.C (PowerSeries.coeff n F) * PowerSeries.X ^ n := by
    change (p n).eval₂ _ _ = _
    rw [eval₂_scale_of_isWeightedHomogeneous _ _ _ (hweight n), ← hom_eval₂, hp]
    exact mul_comm _ _
  refine ⟨∑ n ∈ Finset.range (d + 1), p n, .sum _ _ _ (fun n _ => htotal n), ?_⟩
  change g (∑ n ∈ Finset.range (d + 1), p n) = F
  ext n
  rw [map_sum, map_sum]
  simp only [hg, PowerSeries.coeff_C_mul_X_pow, Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · simp [hp, vanish n (by simpa using hn : d < n)]

variable {k : Type*} [CommRing k] [IsDomain k] [CharZero k]

/-- The two scaling identities for the coefficient ring and the series
parameter suffice for polynomial reconstruction when the coefficients descend
to the polynomial ring. -/
theorem exists_polynomial_of_scaled_series
    (j : MvPolynomial ι k →+* A) (hj : Function.Injective j)
    (w : ι → ℕ) (hw : ∀ i, w i ≤ 1) (d : ℕ) (F : PowerSeries A)
    (sTotal sWeight : A →+* A)
    (hTotal : ∀ p, sTotal (j p) = j (scaleVariables (2 : k) (fun _ => 1) p))
    (hWeight : ∀ p, sWeight (j p) = j (scaleVariables (2 : k) w p))
    (hFtotal : PowerSeries.map sTotal F =
      PowerSeries.C ((2 : A) ^ d) * F)
    (hFweight : PowerSeries.map sWeight F = PowerSeries.rescale (2 : A) F)
    (hF : ∀ n, PowerSeries.coeff n F ∈ Set.range j) :
    ∃ Q : MvPolynomial ι k, Q.IsWeightedHomogeneous (fun _ => 1) d ∧
      Q.eval₂ (PowerSeries.C.comp (j.comp C))
        (fun i => (PowerSeries.X : PowerSeries A) ^ w i * PowerSeries.C (j (X i))) = F := by
  choose p hp using hF
  have hs (s : A →+* A) (v : ι → ℕ) (n m : ℕ)
      (hv : s (j (p n)) = j (scaleVariables (2 : k) v (p n)))
      (he : PowerSeries.coeff n (PowerSeries.map s F) = (2 : A) ^ m * PowerSeries.coeff n F) :
      (p n).IsWeightedHomogeneous v m := by
    apply isWeightedHomogeneous_of_scaleVariables
    apply hj
    rw [← hv, hp, ← PowerSeries.coeff_map, he]
    have htwo : j (C (2 : k)) = (2 : A) := map_ofNat (j.comp C) 2
    rw [map_mul, map_pow C, map_pow j, htwo, hp]
  refine exists_polynomial_of_weighted_coefficients (j.comp C) (fun i => j (X i))
    w hw d F p (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · rw [← hom_eval₂, eval₂_eta, hp]
  · exact hs sTotal _ n d (hTotal _) (by rw [hFtotal, PowerSeries.coeff_C_mul])
  · exact hs sWeight _ n n (hWeight _) (by rw [hFweight, PowerSeries.coeff_rescale])

end Langlands.Algebra.HarishChandra.PolynomialArc
