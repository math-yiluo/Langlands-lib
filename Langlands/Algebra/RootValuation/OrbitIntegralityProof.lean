import Langlands.Algebra.RootValuation.RowReductionProof
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Recovering integral components from symmetric values -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RootValuation

open PowerSeries

variable {K I : Type*} [Field K] [Fintype I]

private theorem scale_symmetric_sum {D : Type*} [CommSemiring D] (t : D) (a : I → D) (r : ℕ) :
    (∑ S ∈ Finset.univ.powersetCard r, ∏ i ∈ S, (t * a i)) =
      t ^ r * ∑ S ∈ Finset.univ.powersetCard r, ∏ i ∈ S, a i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]

private theorem symmetric_saturation {R : ValuationSubring K} {A : Subring (I → PowerSeries K)}
    (hs : IntegralSymmetricValues R A) {b : I → PowerSeries K} (hb : b ∈ parameterSaturation A)
    (r n : ℕ) : coeff n (∑ S ∈ Finset.univ.powersetCard r, ∏ i ∈ S, b i) ∈ R := by
  obtain ⟨m, hm⟩ := hb
  have h := hs _ hm r (n + m * r)
  rwa [scale_symmetric_sum, ← pow_mul, coeff_X_pow_mul] at h

/-- Evaluating the elementary symmetric expansion at the negative reciprocal
of a nonintegral entry would express that entry as an element of the ring. -/
private theorem mem_of_symmetric_sums {R : ValuationSubring K} (a : I → K)
    (ha : ∀ r, (∑ S ∈ Finset.univ.powersetCard r, ∏ j ∈ S, a j) ∈ R) (i : I) : a i ∈ R := by
  by_contra h
  have hi : a i ≠ 0 := fun he => h (he ▸ R.zero_mem)
  let t := -(a i)⁻¹
  have ht : t ∈ R := R.neg_mem _ ((R.mem_or_inv_mem (a i)).resolve_left h)
  have hz : (∏ j, (1 + t * a j)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [t, hi]
  rw [Finset.prod_one_add, Finset.sum_powerset, Finset.sum_range_succ'] at hz
  simp only [scale_symmetric_sum, pow_succ', Finset.powersetCard_zero, Finset.sum_singleton,
    Finset.prod_empty, mul_assoc, ← Finset.mul_sum] at hz
  have he := congrArg (a i * ·) hz
  simp only [mul_add, mul_one, mul_zero, ← mul_assoc, t, mul_neg, mul_inv_cancel₀ hi,
    neg_mul, one_mul, neg_add_eq_zero] at he
  apply h
  rw [← he]
  exact R.toSubring.sum_mem fun r _ => R.mul_mem _ _ (R.pow_mem ht r) (ha (r + 1))

private theorem constant_mem {R : ValuationSubring K} {A : Subring (I → PowerSeries K)}
    (hs : IntegralSymmetricValues R A) {b : I → PowerSeries K} (hb : b ∈ A) (i : I) :
    constantCoeff (b i) ∈ R := by
  apply mem_of_symmetric_sums (fun j => constantCoeff (b j)) _ i
  intro r
  simpa only [coeff_zero_eq_constantCoeff_apply, map_sum, map_prod] using hs _ hb r 0

variable [DecidableEq I]

/-- Take the linear combination prescribed by one row of the inverse constant matrix. -/
private theorem exists_indicator {R : ValuationSubring K} {A : Subring (I → PowerSeries K)}
    (hC : ∀ a ∈ R, (fun _ : I => C a) ∈ A) (hs : IntegralSymmetricValues R A)
    (M : Matrix I I (PowerSeries K)) (hM : ∀ k, M k ∈ A) (hd : UnitLeadingTerm R 0 M.det)
    (i : I) : ∃ e ∈ A, ∀ j, constantCoeff (e j) = if i = j then 1 else 0 := by
  let P := constantCoeff.mapMatrix M
  have hP : P.det ≠ 0 ∧ P.det ∈ R ∧ P.det⁻¹ ∈ R := by
    simpa only [coeff_zero_eq_constantCoeff_apply, RingHom.map_det, P] using hd.2
  have hadj (k : I) : P.adjugate i k ∈ R := by
    let Q : Matrix I I R := Matrix.of fun j l => ⟨P j l, constant_mem hs (hM j) l⟩
    have hQ : R.subtype.mapMatrix Q = P := rfl
    rw [← hQ, ← RingHom.map_adjugate]
    exact (Q.adjugate i k).property
  refine ⟨(fun _ : I => C P.det⁻¹) *
    ∑ k, (fun _ : I => C (P.adjugate i k)) * M k, ?_, ?_⟩
  · exact A.mul_mem (hC _ hP.2.2) (A.sum_mem fun k _ => A.mul_mem (hC _ (hadj k)) (hM k))
  · intro j
    simp only [Pi.mul_apply, Finset.sum_apply, map_mul, map_sum, constantCoeff_C]
    change P.det⁻¹ * (P.adjugate * P) i j = _
    rw [Matrix.adjugate_mul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hP.1,
      one_mul, Matrix.one_apply]

omit [Fintype I] in
/-- Raise the precision of an indicator to `N` in a single polynomial step. -/
private theorem refine_indicator {A : Subring (I → PowerSeries K)} (i : I)
    {e : I → PowerSeries K} (he : e ∈ A)
    (hc : ∀ j, constantCoeff (e j) = if i = j then 1 else 0) (N : ℕ) :
    ∃ p ∈ A, X ^ N ∣ 1 - p i ∧ ∀ j, j ≠ i → X ^ N ∣ p j := by
  refine ⟨1 - (1 - e ^ N) ^ N, A.sub_mem A.one_mem
    (A.pow_mem (A.sub_mem A.one_mem (A.pow_mem he N)) N), ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.one_apply, Pi.pow_apply, sub_sub_cancel]
    apply pow_dvd_pow_of_dvd
    rw [X_dvd_iff]
    simp [hc]
  · intro j hji
    have hj : X ∣ e j := X_dvd_iff.mpr (by simp [hc, Ne.symm hji])
    simp only [Pi.sub_apply, Pi.one_apply, Pi.pow_apply]
    apply dvd_trans _ (one_sub_dvd_one_sub_pow _ N)
    rw [sub_sub_cancel]
    exact pow_dvd_pow_of_dvd hj N

/-- The first symmetric sum of the product with the lifted indicator
reads off a single coefficient. -/
private theorem coeff_mem_of_unit_constant {R : ValuationSubring K} {A : Subring (I → PowerSeries K)}
    (hC : ∀ a ∈ R, (fun _ : I => C a) ∈ A) (hs : IntegralSymmetricValues R A)
    (M : Matrix I I (PowerSeries K)) (hM : ∀ k, M k ∈ A) (hd : UnitLeadingTerm R 0 M.det)
    (b : I → PowerSeries K) (hb : b ∈ A) (i : I) (n : ℕ) : coeff n (b i) ∈ R := by
  obtain ⟨e, he, hc⟩ := exists_indicator hC hs M hM hd i
  obtain ⟨p, hp, hi, hj⟩ := refine_indicator i he hc (n + 1)
  have h : (∑ j, coeff n (p j * b j)) ∈ R := by
    simpa [Finset.powersetCard_one, map_sum] using hs _ (A.mul_mem hp hb) 1 n
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h
  · have heq := X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hi (b i)) n (Nat.lt_succ_self n)
    rw [sub_mul, one_mul, map_sub, sub_eq_zero] at heq
    exact heq.symm ▸ h
  · exact fun j _ hji => X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (hj j hji) (b j)) n
      (Nat.lt_succ_self n)

/-- Integral symmetric values force all component coefficients to be integral
when a matrix of rows has determinant with unit leading coefficient. -/
theorem orbitIntegrality : OrbitIntegralityStatement := by
  intro K I _ _ _ R A hC hX hs B d hB hd b hb i n
  obtain ⟨M, hM, hm⟩ := rowReduction K I R A hC hX B d hB hd
  have hAS := le_parameterSaturationSubring A hX
  have hsym : IntegralSymmetricValues R (parameterSaturationSubring A hX) :=
    fun _ hx => symmetric_saturation hs hx
  exact coeff_mem_of_unit_constant (fun a ha => hAS (hC a ha)) hsym M
    hM hm b (hAS hb) i n

end Langlands.RootValuation
