import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerGaussExpansion
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussSumWellDefinedProof

/-! # Congruence ideals for the rank-two Gauss expansion -/

noncomputable section

set_option autoImplicit false

open Filter Set Topology IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.HeckeFunctionalEquation
open scoped NumberField

namespace Langlands.KazhdanPatterson

universe u

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- The integral ideal with prescribed exponents at the finite places of `S`. -/
def kpRankTwoGaussLevelIdeal (S : Finset (FinitePlace K)) (e : FinitePlace K → ℕ) : Ideal (𝓞 K) :=
  ∏ v ∈ S, v.asIdeal ^ e v

omit [NumberField K] in
theorem kpRankTwoGaussLevelIdeal_ne_bot (S : Finset (FinitePlace K)) (e : FinitePlace K → ℕ) :
    kpRankTwoGaussLevelIdeal S e ≠ ⊥ :=
  Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.ne_bot

theorem kpRankTwoGaussLevelIdeal_le_pow {S : Finset (FinitePlace K)}
    (e : FinitePlace K → ℕ) {v : FinitePlace K} (hv : v ∈ S) :
    kpRankTwoGaussLevelIdeal S e ≤ v.asIdeal ^ e v :=
  Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem (fun w : FinitePlace K => w.asIdeal ^ e w) hv)

private theorem eq_of_asIdeal_dvd {v w : FinitePlace K} (h : v.asIdeal ∣ w.asIdeal) : v = w :=
  HeightOneSpectrum.asIdeal_injective (w.isMaximal.eq_of_le v.isPrime.ne_top
    (Ideal.dvd_iff_le.mp h)).symm

/-- When the specified exponents are positive, the support of the ideal is exactly `S`. -/
theorem mem_iff_kpRankTwoGaussLevelIdeal_le {S : Finset (FinitePlace K)}
    {e : FinitePlace K → ℕ} (he : ∀ v ∈ S, 0 < e v) (v : FinitePlace K) :
    v ∈ S ↔ kpRankTwoGaussLevelIdeal S e ≤ v.asIdeal := by
  constructor
  · intro hv
    refine (kpRankTwoGaussLevelIdeal_le_pow e hv).trans ?_
    rw [← Ideal.dvd_iff_le]
    exact dvd_pow_self _ (he v hv).ne'
  · intro h
    obtain ⟨w, hw, hd⟩ := (v.prime.dvd_finsetProd_iff (fun w : FinitePlace K => w.asIdeal ^ e w)).mp
      (Ideal.dvd_iff_le.mpr h)
    exact eq_of_asIdeal_dvd (v.prime.dvd_of_dvd_pow hd) ▸ hw

private theorem not_le_succ_pow {S : Finset (FinitePlace K)} (e : FinitePlace K → ℕ)
    {v : FinitePlace K} (hv : v ∈ S) :
    ¬ kpRankTwoGaussLevelIdeal S e ≤ v.asIdeal ^ (e v + 1) := by
  classical
  intro h
  have hd := Ideal.dvd_iff_le.mpr h
  rw [kpRankTwoGaussLevelIdeal, ← Finset.mul_prod_erase _ _ hv, pow_succ] at hd
  have hvd := (mul_dvd_mul_iff_left (pow_ne_zero _ v.ne_bot)).mp hd
  obtain ⟨w, hw, hdw⟩ := (v.prime.dvd_finsetProd_iff (fun w : FinitePlace K => w.asIdeal ^ e w)).mp hvd
  exact (Finset.mem_erase.mp hw).1 (eq_of_asIdeal_dvd (v.prime.dvd_of_dvd_pow hdw)).symm

private theorem valuation_of_integer (v : FinitePlace K) (a : 𝓞 K) :
    Valued.v (algebraMap K (FiniteCompletion K v) (a : K)) = v.intValuation a :=
  (valuedAdicCompletion_eq_valuation' (K := K) v (a : K)).trans
    (v.valuation_of_algebraMap (K := K) a)

/-- An element below the valuation cutoff of the specified exponent is a product of an
integer from the global ideal and an element of the completed integer ring. -/
theorem kpRankTwoGaussLevelIdeal_mem_local_iff {S : Finset (FinitePlace K)}
    (e : FinitePlace K → ℕ) {v : FinitePlace K} (hv : v ∈ S) (x : FiniteCompletion K v) :
    Valued.v x ≤ WithZero.exp (-(e v : ℤ)) ↔
      ∃ a ∈ kpRankTwoGaussLevelIdeal S e, ∃ y : v.adicCompletionIntegers K,
        x = algebraMap K (FiniteCompletion K v) (a : K) * y := by
  constructor
  · intro hx
    obtain ⟨a, ha, hav⟩ := Set.not_subset.mp (not_le_succ_pow e hv)
    have hle := (v.intValuation_le_pow_iff_mem a (e v)).mpr (kpRankTwoGaussLevelIdeal_le_pow e hv ha)
    have hgt := lt_of_not_ge (fun h => hav ((v.intValuation_le_pow_iff_mem a (e v + 1)).mp h))
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, map_zero] at hgt
      exact (not_lt_of_ge zero_le) hgt
    have hva : Valued.v (algebraMap K (FiniteCompletion K v) (a : K)) = WithZero.exp (-(e v : ℤ)) := by
      rw [valuation_of_integer, v.intValuation_if_neg ha0] at ⊢
      rw [v.intValuation_if_neg ha0, WithZero.exp_le_exp] at hle
      rw [v.intValuation_if_neg ha0, WithZero.exp_lt_exp] at hgt
      congr 1
      omega
    have ha' : algebraMap K (FiniteCompletion K v) (a : K) ≠ 0 := by
      intro h
      rw [h, map_zero] at hva
      exact WithZero.exp_ne_zero hva.symm
    let y := x / algebraMap K (FiniteCompletion K v) (a : K)
    have hy : y ∈ v.adicCompletionIntegers K := by
      rw [mem_adicCompletionIntegers, show y = _ from rfl, map_div₀, hva,
        div_le_one₀ WithZero.exp_pos]
      exact hx
    exact ⟨a, ha, ⟨y, hy⟩, by dsimp [y]; rw [mul_comm, div_mul_cancel₀ _ ha']⟩
  · rintro ⟨a, ha, y, rfl⟩
    rw [map_mul, valuation_of_integer]
    exact (mul_le_of_le_one_right' y.property).trans
      ((v.intValuation_le_pow_iff_mem a (e v)).mpr (kpRankTwoGaussLevelIdeal_le_pow e hv ha))

private theorem exists_local_exponent_for_gauss_argument (ψ : AddChar (Adeles K) Circle)
    (hψ : Continuous ψ) (X : K) (v : FinitePlace K) (m : ℕ) :
    ∃ e ≥ m, 0 < e ∧ ∀ a ∈ v.asIdeal ^ e, ∀ y : v.adicCompletionIntegers K,
      ψ (finiteAdditiveInclusion K v (algebraMap K (FiniteCompletion K v) (X * (a : K)) * y)) = 1 := by
  let θ := ψ.compAddMonoidHom (finiteAdditiveInclusion K v)
  have hθ : Continuous θ := hψ.comp (continuous_finiteAdditiveInclusion K v)
  let x := algebraMap K (FiniteCompletion K v) X
  let U : Set (FiniteCompletion K v) := {z | ‖(θ (x * z) : ℂ) - 1‖ < (1 / 2 : ℝ)}
  have hU : U ∈ 𝓝 0 := by
    apply (isOpen_lt ((continuous_subtype_val.comp (hθ.comp (continuous_const.mul continuous_id))).sub
      continuous_const).norm continuous_const).mem_nhds
    change ‖(θ (x * 0) : ℂ) - 1‖ < (1 / 2 : ℝ)
    simp
  obtain ⟨k, hk⟩ := (topologicalData v).exists_additiveLattice_subset hU
  let e := max (m + 1) (-k).toNat
  have he : -(e : ℤ) ≤ k := by
    have h := le_max_right (m + 1) (-k).toNat
    change (-k).toNat ≤ e at h
    omega
  refine ⟨e, (Nat.le_succ m).trans (le_max_left _ _), lt_of_lt_of_le (Nat.zero_lt_succ _) (le_max_left _ _),
    fun a ha y => ?_⟩
  let z := algebraMap K (FiniteCompletion K v) (a : K) * (y : FiniteCompletion K v)
  have hz : z ∈ (topologicalData v).additiveLattice k := by
    rw [Hecke.mem_additiveLattice_iff_valued]
    change Valued.v (algebraMap K (FiniteCompletion K v) (a : K) * (y : FiniteCompletion K v)) ≤ _
    rw [map_mul, valuation_of_integer]
    exact (mul_le_of_le_one_right' y.property).trans
      (((v.intValuation_le_pow_iff_mem a e).mpr ha).trans (WithZero.exp_le_exp.mpr he))
  change θ (algebraMap K (FiniteCompletion K v) (X * (a : K)) * y) = 1
  rw [map_mul (algebraMap K (FiniteCompletion K v)), mul_assoc]
  change θ (x * z) = 1
  apply Subtype.ext
  apply Langlands.complex_eq_one_of_forall_norm_pow_sub_one_lt
  intro j
  have hj := hk (((topologicalData v).additiveLattice k).nsmul_mem hz j)
  change ‖(θ (x * (j • z)) : ℂ) - 1‖ < (1 / 2 : ℝ) at hj
  have hmul : x * (j • z) = j • (x * z) := by
    rw [nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]
  simpa only [hmul, AddChar.map_nsmul_eq_pow, Circle.coe_pow] using hj

/-- For any prescribed lower bounds on the congruence exponents, the Gauss argument condition
holds at some level of larger positive exponents supported on `S`. -/
theorem exists_kpRankTwoGaussLevelIdeal_argument {S : Finset (FinitePlace K)}
    {ψ : AddChar (Adeles K) Circle} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (X : R[S]) (m : FinitePlace K → ℕ) :
    ∃ e : FinitePlace K → ℕ, (∀ v, m v ≤ e v ∧ 0 < e v) ∧
      IsKPRankTwoGaussArgument ψ (kpRankTwoGaussLevelIdeal S e) (X : K) := by
  choose e he hpos hvanish using fun v => exists_local_exponent_for_gauss_argument ψ hψ.1 (X : K) v (m v)
  refine ⟨e, fun v => ⟨he v, hpos v⟩, fun v a y => ?_⟩
  by_cases hv : v ∈ S
  · exact hvanish v a (kpRankTwoGaussLevelIdeal_le_pow e hv a.property) y
  · apply ((hψ.2.2.2 v hv _).mpr ?_) y
    rw [mem_adicCompletionIntegers]
    apply (valuedAdicCompletion_eq_valuation' (K := K) v ((X : K) * (a : 𝓞 K))).trans_le
    rw [map_mul, v.valuation_of_algebraMap]
    exact (mul_le_of_le_one_right' (v.intValuation_le_one a)).trans (X.property v hv)

end Langlands.KazhdanPatterson
