import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussSumBound
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletConvergenceStatement
import Langlands.Global.IdeleAbsoluteValue
import Langlands.Global.Factors.DivisorEulerProduct
import Langlands.Global.Factors.HeckeEulerProduct

/-! # Absolute convergence of the rank-two Gauss sum series -/

noncomputable section

set_option autoImplicit false

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.HeckeDivisor
open Langlands.KazhdanPatterson.KPRankTwoGaussFactor
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussSummability

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- The order of the residue field at a finite place, as a real number. -/
abbrev residueNorm (v : FinitePlace K) : ℝ := (Ideal.absNorm v.asIdeal : ℝ)

theorem two_le_residueNorm (v : FinitePlace K) : (2 : ℝ) ≤ residueNorm v := by
  have h : 2 ≤ Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  exact_mod_cast h

theorem residueNorm_pos (v : FinitePlace K) : 0 < residueNorm v :=
  lt_of_lt_of_le two_pos (two_le_residueNorm v)

/-- The product formula for the normalized absolute values at the finite and infinite places. -/
theorem product_formula (a : Kˣ) :
    (∏ w : InfinitePlace K, ‖algebraMap K (InfiniteCompletion K w) (a : K)‖ ^ w.mult) *
      ∏ᶠ v : FinitePlace K, ‖algebraMap K (FiniteCompletion K v) (a : K)‖ = 1 := by
  have h := IdeleAbsoluteValue.coe_full K (diagonalUnits K a)
  rw [IdeleAbsoluteValue.full_diagonalUnits, Units.val_one, NNReal.coe_one] at h
  exact h.symm

theorem norm_algebraMap_finiteCompletion (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ‖algebraMap K (FiniteCompletion K v) x‖ = residueNorm v ^ WithZero.log (v.valuation K x) := by
  have hval : Valued.v (algebraMap K (FiniteCompletion K v) x) = v.valuation K x :=
    valuedAdicCompletion_eq_valuation' v x
  rw [NumberField.FinitePlace.norm_def, hval,
    WithZeroMulInt.toNNReal_neg_apply _ ((map_ne_zero _).mpr hx), NNReal.coe_zpow,
    NNReal.coe_natCast]

theorem valuation_eq_exp_principalDivisor (a : Kˣ) (v : FinitePlace K) :
    v.valuation K (a : K) = WithZero.exp (-principalDivisor a v) := by
  rw [Hecke.valuation_eq_exp_neg_count v a.ne_zero, principalDivisor_apply]

theorem principalDivisor_nonneg_of_mem {S : Finset (FinitePlace K)} {a : Kˣ}
    (ha : (a : K) ∈ R[S]) {v : FinitePlace K} (hvS : v ∉ S) : 0 ≤ principalDivisor a v := by
  have h := ha v hvS
  rw [valuation_eq_exp_principalDivisor, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

variable {S : Finset (FinitePlace K)} {n : ℕ}

theorem unitOf_toSInteger (c : KPGaussModulus K S n) :
    unitOf c.toSInteger c.toSInteger_ne_zero = c.val :=
  Units.ext rfl

/-- The normalized absolute value of a modulus at `S` and infinity is the norm of its divisor
outside `S`. -/
theorem kpGaussLocalAbsoluteValue_diagonal (c : KPGaussModulus K S n) :
    kpGaussLocalAbsoluteValue (kpGaussLocalPowerDiagonal ⟨c.val, c.property.2⟩) =
      ∏ v ∈ divisorPlaces S c.val, residueNorm v ^ (principalDivisor c.val v).toNat := by
  classical
  have ha0 : (c.val : K) ≠ 0 := c.val.ne_zero
  have hdisj : Disjoint S (divisorPlaces S c.val) :=
    Finset.disjoint_left.mpr fun v hvS hvD => (mem_divisorPlaces.mp hvD).1 hvS
  have hfin : ∏ᶠ v : FinitePlace K, ‖algebraMap K (FiniteCompletion K v) (c.val : K)‖ =
      (∏ v ∈ S, ‖algebraMap K (FiniteCompletion K v) (c.val : K)‖) *
        ∏ v ∈ divisorPlaces S c.val, ‖algebraMap K (FiniteCompletion K v) (c.val : K)‖ := by
    rw [← Finset.prod_union hdisj]
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    rw [Function.mem_mulSupport] at hv
    by_contra hvSD
    rw [Finset.mem_coe, Finset.mem_union, not_or] at hvSD
    apply hv
    have h1 : v.valuation K (c.val : K) = 1 :=
      le_antisymm (c.property.1 v hvSD.1)
        (not_lt.mp fun h => hvSD.2 (mem_divisorPlaces.mpr ⟨hvSD.1, h⟩))
    rw [norm_algebraMap_finiteCompletion v ha0, h1, WithZero.log_one, zpow_zero]
  have hpf := product_formula c.val
  rw [hfin] at hpf
  have hLA : kpGaussLocalAbsoluteValue (kpGaussLocalPowerDiagonal ⟨c.val, c.property.2⟩) =
      (∏ v : ↥S, ‖algebraMap K (FiniteCompletion K v.1) (c.val : K)‖) *
        ∏ w : InfinitePlace K, ‖algebraMap K (InfiniteCompletion K w) (c.val : K)‖ ^ w.mult :=
    rfl
  rw [hLA, Finset.prod_coe_sort S (fun v => ‖algebraMap K (FiniteCompletion K v) (c.val : K)‖)]
  have hPS : (∏ v ∈ S, ‖algebraMap K (FiniteCompletion K v) (c.val : K)‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => norm_ne_zero_iff.mpr
      ((map_ne_zero (algebraMap K (FiniteCompletion K v))).mpr ha0)
  rw [eq_inv_of_mul_eq_one_left hpf, mul_inv, ← mul_assoc, mul_inv_cancel₀ hPS, one_mul,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun v hv => ?_
  have hvS := (mem_divisorPlaces.mp hv).1
  have hnn := principalDivisor_nonneg_of_mem c.property.1 hvS
  rw [norm_algebraMap_finiteCompletion v ha0, valuation_eq_exp_principalDivisor,
    WithZero.log_exp, zpow_neg, inv_inv, ← zpow_natCast, Int.toNat_of_nonneg hnn]

theorem norm_onDiagonal (φ : KPGaussSeriesCharacter K S n) {σ : ℝ}
    (hσ : φ.HasAbsoluteExponent σ) (c : KPGaussModulus K S n) :
    ‖(φ.onDiagonal ⟨c.val, c.property.2⟩ : ℂ)‖ =
      ∏ v ∈ divisorPlaces S c.val,
        residueNorm v ^ (-(σ * ((principalDivisor c.val v).toNat : ℝ))) := by
  rw [KPGaussSeriesCharacter.onDiagonal, hσ, kpGaussLocalAbsoluteValue_diagonal, Real.rpow_eq_pow,
    ← Real.finsetProd_rpow _ _ (fun v _ => pow_nonneg (residueNorm_pos v).le _)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (residueNorm_pos v).le]
  congr 1
  ring

/-- The divisor of a modulus at the finite places outside `S`. -/
def modulusDivisor (c : KPGaussModulus K S n) : FinitePlace K →₀ ℤ := by
  classical
  exact (principalDivisor c.val).filter (fun v => v ∉ S)

open Classical in
theorem modulusDivisor_apply (c : KPGaussModulus K S n) (v : FinitePlace K) :
    modulusDivisor c v = if v ∈ S then 0 else principalDivisor c.val v := by
  classical
  unfold modulusDivisor
  rw [Finsupp.filter_apply]
  by_cases hv : v ∈ S <;> simp [hv]

theorem support_modulusDivisor (c : KPGaussModulus K S n) :
    (modulusDivisor c).support = divisorPlaces S c.val := by
  classical
  ext v
  rw [Finsupp.mem_support_iff, modulusDivisor_apply, mem_divisorPlaces,
    valuation_eq_exp_principalDivisor, WithZero.exp_lt_one_iff]
  by_cases hv : v ∈ S
  · simp [hv]
  · have := principalDivisor_nonneg_of_mem c.property.1 hv
    rw [ite_eq_right hv]
    simp only [hv, not_false_eq_true, true_and]
    omega

theorem class_eq_of_modulusDivisor_eq {c c' : KPGaussModulus K S n}
    (h : modulusDivisor c = modulusDivisor c') :
    Quotient.mk (kpGaussModulusSetoid K S n) c = Quotient.mk (kpGaussModulusSetoid K S n) c' := by
  have hval : ∀ v ∉ S, v.valuation K (c'.val : K) = v.valuation K (c.val : K) := by
    intro v hv
    have hv' := DFunLike.congr_fun h v
    rw [modulusDivisor_apply, modulusDivisor_apply, ite_eq_right hv, ite_eq_right hv] at hv'
    rw [valuation_eq_exp_principalDivisor, valuation_eq_exp_principalDivisor, hv']
  let u₀ : Kˣ := c'.val * c.val⁻¹
  have hu₀ : ∀ v ∉ S, v.valuation K (u₀ : K) = 1 := by
    intro v hv
    have hc0 : v.valuation K (c.val : K) ≠ 0 := (map_ne_zero _).mpr c.val.ne_zero
    change v.valuation K ((c'.val : K) * ((c.val⁻¹ : Kˣ) : K)) = 1
    rw [Units.val_inv_eq_inv_val, map_mul, map_inv₀, hval v hv, mul_inv_cancel₀ hc0]
  have hu₀' : ∀ v ∉ S, v.valuation K ((u₀⁻¹ : Kˣ) : K) = 1 := by
    intro v hv
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu₀ v hv, inv_one]
  let u : (R[S])ˣ :=
    { val := ⟨u₀, fun v hv => (hu₀ v hv).le⟩
      inv := ⟨(u₀⁻¹ : Kˣ), fun v hv => (hu₀' v hv).le⟩
      val_inv := Subtype.ext (Units.mul_inv u₀)
      inv_val := Subtype.ext (Units.inv_mul u₀) }
  have hu : Units.map (algebraMap R[S] K).toMonoidHom u = u₀ := Units.ext rfl
  have humem : u ∈ kpGaussModulusUnits S n := by
    change Units.map (algebraMap R[S] K).toMonoidHom u ∈ kpGaussLocallyNthPowers S n
    rw [hu]
    exact mul_mem c'.property.2 (inv_mem c.property.2)
  apply Quotient.sound
  change (QuotientGroup.mk c.val : Kˣ ⧸ (kpGaussModulusUnits S n).map
    (Units.map (algebraMap R[S] K).toMonoidHom)) = QuotientGroup.mk c'.val
  rw [QuotientGroup.eq]
  refine ⟨u, humem, ?_⟩
  rw [hu, mul_comm]

theorem modulusDivisor_out_injective :
    Function.Injective fun C : KPGaussModulusClass K S n => modulusDivisor C.out := by
  intro C C' h
  rw [← Quotient.out_eq C, ← Quotient.out_eq C']
  exact class_eq_of_modulusDivisor_eq h

theorem localBound_nonneg (X : R[S]) (v : FinitePlace K) (k : ℕ) : 0 ≤ localBound X v k := by
  unfold localBound
  split_ifs <;> positivity

/-- The local weights of the majorant series. -/
def weight (X : R[S]) (σ : ℝ) (v : FinitePlace K) (k : ℤ) : ℂ :=
  if 0 < k then ((localBound X v k.toNat * residueNorm v ^ (-(σ * (k.toNat : ℝ))) : ℝ) : ℂ)
  else 0

theorem norm_coefficient_weight (X : R[S]) (σ : ℝ) (c : KPGaussModulus K S n) :
    ‖DivisorEulerProduct.coefficient ∅ (weight X σ) (modulusDivisor c)‖ =
      ∏ v ∈ divisorPlaces S c.val, localBound X v (principalDivisor c.val v).toNat *
        residueNorm v ^ (-(σ * ((principalDivisor c.val v).toNat : ℝ))) := by
  classical
  unfold DivisorEulerProduct.coefficient
  rw [Finset.empty_union, support_modulusDivisor, norm_prod]
  refine Finset.prod_congr rfl fun v hv => ?_
  have hvS := (mem_divisorPlaces.mp hv).1
  have hpos : 0 < principalDivisor c.val v := by
    have h := (mem_divisorPlaces.mp hv).2
    rw [valuation_eq_exp_principalDivisor, WithZero.exp_lt_one_iff] at h
    omega
  rw [modulusDivisor_apply, ite_eq_right hvS, weight, ite_eq_left hpos, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (localBound_nonneg X v _)
      (Real.rpow_nonneg (residueNorm_pos v).le _))]

/-- Comparison of `q_v ^ (-t m)` with the geometric sequence of ratio `2 ^ (-t)`. -/
theorem residueNorm_rpow_neg_mul_le (v : FinitePlace K) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    residueNorm v ^ (-(t * (m : ℝ))) ≤ ((2 : ℝ) ^ (-t)) ^ m := by
  rw [show -(t * (m : ℝ)) = (-t) * (m : ℝ) by ring,
    Real.rpow_mul_natCast (residueNorm_pos v).le]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (residueNorm_pos v).le _)
    (Real.rpow_le_rpow_of_nonpos two_pos (two_le_residueNorm v) (neg_nonpos.mpr ht)) m

open Classical in
/-- The majorant of the weights at exponent one. -/
def firstMajorant (X : R[S]) (hX : X ≠ 0) (σ : ℝ) (v : FinitePlace K) : ℝ :=
  residueNorm v ^ (-(σ - 1 / 2)) +
    if v ∈ S ∪ divisorPlaces S (unitOf X hX) then residueNorm v ^ (1 - σ) else 0

/-- The geometric majorant of the weights at exponents at least two. -/
def tailMajorant (σ : ℝ) (k : ℤ) : ℝ :=
  if 2 ≤ k then ((2 : ℝ) ^ (-(σ - 1))) ^ (k - 2).toNat else 0

theorem firstMajorant_nonneg (X : R[S]) (hX : X ≠ 0) (σ : ℝ) (v : FinitePlace K) :
    0 ≤ firstMajorant X hX σ v := by
  classical
  have hq := (residueNorm_pos v).le
  unfold firstMajorant
  split_ifs
  · exact add_nonneg (Real.rpow_nonneg hq _) (Real.rpow_nonneg hq _)
  · exact add_nonneg (Real.rpow_nonneg hq _) le_rfl

theorem tailMajorant_nonneg (σ : ℝ) (k : ℤ) : 0 ≤ tailMajorant σ k := by
  unfold tailMajorant
  split_ifs
  · exact pow_nonneg (Real.rpow_nonneg zero_le_two _) _
  · exact le_rfl

theorem weight_one_le (X : R[S]) (hX : X ≠ 0) (σ : ℝ) (v : FinitePlace K) :
    localBound X v 1 * residueNorm v ^ (-(σ * ((1 : ℕ) : ℝ))) ≤ firstMajorant X hX σ v := by
  classical
  have hq := residueNorm_pos v
  have hrest : 0 ≤ (if v ∈ S ∪ divisorPlaces S (unitOf X hX) then residueNorm v ^ (1 - σ)
      else 0) := by
    split_ifs
    · exact Real.rpow_nonneg hq.le _
    · exact le_rfl
  unfold firstMajorant localBound
  rw [Nat.cast_one, mul_one]
  by_cases hX1 : v.valuation K (X : K) = 1
  · rw [ite_eq_left ⟨rfl, hX1⟩, Real.sqrt_eq_rpow]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right hrest)
    change residueNorm v ^ (1 / 2 : ℝ) * residueNorm v ^ (-σ) = residueNorm v ^ (-(σ - 1 / 2))
    rw [← Real.rpow_add hq]
    congr 1
    ring
  · have hvF : v ∈ S ∪ divisorPlaces S (unitOf X hX) := by
      by_contra h
      rw [Finset.mem_union, not_or] at h
      exact hX1 (valuation_eq_one_of_not_mem X hX h.1 h.2)
    rw [ite_eq_right (fun h => hX1 h.2), pow_one, ite_eq_left hvF]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (Real.rpow_nonneg hq.le _))
    change residueNorm v * residueNorm v ^ (-σ) = residueNorm v ^ (1 - σ)
    rw [show (1 - σ) = 1 + -σ by ring, Real.rpow_add hq, Real.rpow_one]

theorem norm_weight_le (X : R[S]) (hX : X ≠ 0) {σ : ℝ} (hσ : 1 ≤ σ) (v : FinitePlace K)
    (k : ℤ) :
    ‖weight X σ v k‖ ≤ (if k = 1 then firstMajorant X hX σ v else 0) +
      residueNorm v ^ (-(2 * (σ - 1))) * tailMajorant σ k := by
  have hq := residueNorm_pos v
  have hτ : 0 ≤ residueNorm v ^ (-(2 * (σ - 1))) * tailMajorant σ k :=
    mul_nonneg (Real.rpow_nonneg hq.le _) (tailMajorant_nonneg σ k)
  unfold weight
  by_cases hk : 0 < k
  · rw [ite_eq_left hk, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
      (localBound_nonneg X v _) (Real.rpow_nonneg hq.le _))]
    by_cases hk1 : k = 1
    · subst hk1
      rw [ite_eq_left rfl]
      exact le_trans (weight_one_le X hX σ v) (le_add_of_nonneg_right hτ)
    · rw [ite_eq_right hk1, zero_add]
      have hk2 : 2 ≤ k := by omega
      have hm : 2 ≤ k.toNat := by omega
      have hkm : (k - 2).toNat = k.toNat - 2 := by omega
      unfold tailMajorant localBound
      rw [ite_eq_left hk2, ite_eq_right (fun h => by omega), hkm]
      have hsplit : residueNorm v ^ k.toNat * residueNorm v ^ (-(σ * (k.toNat : ℝ))) =
          residueNorm v ^ (-(2 * (σ - 1))) *
            residueNorm v ^ (-((σ - 1) * ((k.toNat - 2 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hq, ← Real.rpow_add hq]
        congr 1
        rw [Nat.cast_sub hm]
        push_cast
        ring
      change residueNorm v ^ k.toNat * residueNorm v ^ (-(σ * (k.toNat : ℝ))) ≤ _
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (residueNorm_rpow_neg_mul_le v (by linarith) _)
        (Real.rpow_nonneg hq.le _)
  · rw [ite_eq_right hk, norm_zero]
    refine add_nonneg ?_ hτ
    split_ifs
    · exact firstMajorant_nonneg X hX σ v
    · exact le_rfl

theorem summable_firstMajorant (X : R[S]) (hX : X ≠ 0) {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable (firstMajorant X hX σ) := by
  classical
  unfold firstMajorant
  refine (HeckeEulerProduct.summable_absNorm_rpow (K := K) (by linarith : 1 < σ - 1 / 2)).add ?_
  exact summable_of_ne_finset_zero (s := S ∪ divisorPlaces S (unitOf X hX))
    fun v hv => ite_eq_right hv

theorem summable_tailMajorant {σ : ℝ} (hσ : 1 < σ) : Summable (tailMajorant σ) := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(σ - 1)) := Real.rpow_nonneg zero_le_two _
  have hr1 : (2 : ℝ) ^ (-(σ - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hinj : Function.Injective fun j : ℕ => (j : ℤ) + 2 := fun a b h => by
    simpa using h
  rw [← hinj.summable_iff]
  · refine (summable_geometric_of_lt_one hr0 hr1).congr fun j => ?_
    change _ = tailMajorant σ ((j : ℤ) + 2)
    unfold tailMajorant
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  · intro k hk
    unfold tailMajorant
    exact ite_eq_right fun h2 =>
      hk ⟨(k - 2).toNat, show (((k - 2).toNat : ℕ) : ℤ) + 2 = k by omega⟩

/-- The local weights satisfy the summability hypothesis of the divisor Euler product
for `σ > 3/2`. -/
theorem summable_weight (X : R[S]) (hX : X ≠ 0) {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable (fun p : FinitePlace K × ℤ =>
      if p.2 = 0 then (0 : ℝ) else ‖weight X σ p.1 p.2‖) := by
  have h1 : Summable (fun p : FinitePlace K × ℤ =>
      if p.2 = 1 then firstMajorant X hX σ p.1 else 0) := by
    have hinj : Function.Injective fun v : FinitePlace K => (v, (1 : ℤ)) :=
      fun a b h => (Prod.mk.inj h).1
    rw [← hinj.summable_iff]
    · refine (summable_firstMajorant X hX hσ).congr fun v => ?_
      change _ = if (1 : ℤ) = 1 then firstMajorant X hX σ v else 0
      rw [ite_eq_left rfl]
    · rintro ⟨v, k⟩ hk
      refine ite_eq_right fun h1 => hk ⟨v, ?_⟩
      change (v, (1 : ℤ)) = (v, k)
      rw [show k = 1 from h1]
  have h2 : Summable (fun p : FinitePlace K × ℤ =>
      residueNorm p.1 ^ (-(2 * (σ - 1))) * tailMajorant σ p.2) :=
    (HeckeEulerProduct.summable_absNorm_rpow (K := K)
      (by linarith : 1 < 2 * (σ - 1))).mul_of_nonneg (summable_tailMajorant (by linarith))
      (fun v => Real.rpow_nonneg (residueNorm_pos v).le _) (fun k => tailMajorant_nonneg σ k)
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (h1.add h2)
  · split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  · by_cases h0 : p.2 = 0
    · rw [ite_eq_left h0]
      refine add_nonneg ?_
        (mul_nonneg (Real.rpow_nonneg (residueNorm_pos _).le _) (tailMajorant_nonneg σ _))
      split_ifs
      · exact firstMajorant_nonneg X hX σ p.1
      · exact le_rfl
    · rw [ite_eq_right h0]
      exact norm_weight_le X hX (by linarith) p.1 p.2

variable [NeZero n]

theorem norm_kpGaussDirichletTerm_le (hζ : (primitiveRoots n K).Nonempty)
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : R[S]) (φ : KPGaussSeriesCharacter K S n)
    (T : KPGaussRepresentativeFamily ψ S n X) {σ : ℝ} (hσ : φ.HasAbsoluteExponent σ)
    (C : KPGaussModulusClass K S n) :
    ‖kpGaussDirichletTerm hζ ε ψ X φ T C‖ ≤
      ‖DivisorEulerProduct.coefficient ∅ (weight X σ) (modulusDivisor C.out)‖ := by
  have hg := norm_kpRestrictedGaussSum_le hζ htame ε hψ X C.out.toSInteger
    C.out.toSInteger_ne_zero (T C).val (T C).property
  simp only [localOrder, unitOf_toSInteger] at hg
  rw [kpGaussDirichletTerm, norm_mul, norm_onDiagonal φ hσ, norm_coefficient_weight,
    Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right hg
    (Finset.prod_nonneg fun v _ => Real.rpow_nonneg (residueNorm_pos v).le _)

/-- Absolute convergence of the rank-two Gauss sum series for `σ > 3/2`. -/
theorem summable_norm_kpGaussDirichletTerm (hζ : (primitiveRoots n K).Nonempty)
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X : R[S]) (hX : X ≠ 0)
    (φ : KPGaussSeriesCharacter K S n) (T : KPGaussRepresentativeFamily ψ S n X) {σ : ℝ}
    (hσ : φ.HasAbsoluteExponent σ) (h32 : (3 : ℝ) / 2 < σ) :
    Summable fun C => ‖kpGaussDirichletTerm hζ ε ψ X φ T C‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_kpGaussDirichletTerm_le hζ htame ε hψ X φ T hσ)
    ((DivisorEulerProduct.summable_norm_coefficient ∅ (weight X σ)
      (summable_weight X hX h32)).comp_injective modulusDivisor_out_injective)

end Langlands.KazhdanPatterson.KPRankTwoGaussSummability
