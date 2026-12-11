import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussRebase
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussRootExponent
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussRootPole

/-! # Local control from the rank-two Whittaker continuation -/

noncomputable section

set_option autoImplicit false

open Filter Set Topology
open Langlands.Analysis.Meromorphic Langlands.Covering.GenuineAutomorphic Langlands.Global
open scoped Manifold NNReal NumberField

namespace Langlands.KazhdanPatterson

universe u w

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
variable {D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A}
variable {c : ℤ}

local notation "P" => Fin 2 → ℂ
local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K
local notation "‖" x "‖ᵢ" => (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)

private theorem rankTwo_simple_root {i j : Fin 2} (h : j.val = i.val + 1) : i = 0 ∧ j = 1 := by
  constructor <;> apply Fin.ext <;> omega

/-- The convergence chamber of the Eisenstein series for inducing data with a Gauss root
character. -/
theorem kpRankTwoGaussEisensteinChamber_iff
    [IsPrincipalIdealRing R[K, S]] {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) {σ : ℝ} (hφ : φ.HasAbsoluteExponent σ)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin 2 → ℝ}
    (hl : IsKPEisensteinExponent D c ω l)
    (hroot : IsKPRootPowerHeckeCharacter D c ω 0 1 (kpGaussRootCharacter n χ)) (ν : P) :
    ν ∈ kpRankTwoGaussEisensteinChamber σ ↔
      IsKPEisensteinDominant (fun i => l i + (ν i).re) := by
  have hgap := kpGaussRoot_exponent_gap hχ hφ hl hroot ν
  change 2 < σ + (kpRankTwoRootGap ν).re ↔ _
  constructor
  · intro h i j hij
    obtain ⟨rfl, rfl⟩ := rankTwo_simple_root hij
    linarith
  · intro h
    have := h 0 1 (by decide)
    linarith

/-- An inducing character in rank two is exceptional exactly when its positive root character
is the idele norm. -/
theorem kpRankTwo_exceptional_iff_rootCharacter_onIdeles
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {χ : HeckeCharacter K}
    (hroot : IsKPRootPowerHeckeCharacter D c ω 0 1 χ) :
    IsKPAdelicExceptionalCharacter D c ω ↔ ∀ x : Ideles K, (χ.onIdeles x : ℂ) = ‖x‖ᵢ := by
  constructor
  · intro h x
    exact h.rootCharacter_eq (by decide) hroot x
  · intro h i j hij
    obtain ⟨rfl, rfl⟩ := rankTwo_simple_root hij
    intro x m m' hm hm' hmem
    rw [← hroot x m m' hm hm' hmem, h x]

private theorem differentiable_finsetProduct {ι : Type*} {r : ℕ} (I : Finset ι)
    {f : ι → (Fin r → ℂ) → ℂ} (hf : ∀ i ∈ I, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun ν => ∏ i ∈ I, f i ν) := by
  classical
  intro ν
  exact (HasFDerivAt.finsetProd (g' := fun i => fderiv ℂ (f i) ν)
    fun i hi => (hf i hi ν).hasFDerivAt).differentiableAt

/-- The reciprocal of the product of the shifted metaplectic gamma factors over the
complex places. -/
def kpComplexMetaplecticGammaProductInv {ι : Type*} [Fintype ι] {r : ℕ}
    (n : ℕ) (k : ι → Fin r → ℤ) (s : ι → Fin r → ℂ) (ν : Fin r → ℂ) : ℂ :=
  (∏ v, kpComplexMetaplecticGammaFactor n (k v) (s v + ν))⁻¹

/-- The reciprocal archimedean gamma product is entire in the flat parameters. -/
theorem differentiable_kpComplexMetaplecticGammaProduct_inv {ι : Type*} [Fintype ι] {r : ℕ}
    (n : ℕ) (k : ι → Fin r → ℤ) (s : ι → Fin r → ℂ) :
    Differentiable ℂ (kpComplexMetaplecticGammaProductInv n k s) := by
  classical
  change Differentiable ℂ (fun ν : Fin r → ℂ =>
    (∏ v, kpComplexMetaplecticGammaFactor n (k v) (s v + ν))⁻¹)
  simp only [kpComplexMetaplecticGammaFactor, kpComplexLFactor, ← Finset.prod_inv_distrib,
    mul_inv_rev, Pi.add_apply]
  refine differentiable_finsetProduct _ fun v _ => ?_
  refine differentiable_finsetProduct _ fun p _ => ?_
  refine differentiable_finsetProduct _ fun j _ => ?_
  exact (Complex.differentiable_Gammaℂ_inv.comp (by fun_prop)).mul (differentiable_const _)

/-- The rank-two local regularity and limit clauses of Corollary II.2.4 give the control at the
origin required for rebasing the Gauss comparison. An entire multiplier preserves both the
holomorphic representative and the bound after multiplication by the root coordinate. -/
theorem hasKPRankTwoGaussLocalComparison_of_whittaker
    [IsPrincipalIdealRing R[K, S]] {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) {σ : ℝ} (hφ : φ.HasAbsoluteExponent σ)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin 2 → ℝ}
    (hl : IsKPEisensteinExponent D c ω l)
    (hroot : IsKPRootPowerHeckeCharacter D c ω 0 1 (kpGaussRootCharacter n χ))
    (k : InfinitePlace K → Fin 2 → ℤ) (s : InfinitePlace K → P)
    {Λ : ℂ → ℂ} (hΛ : (kpGaussRootCharacter n χ).IsCompletedLFunction Λ)
    {G : ℂ → ℂ} {M Φ : P → ℂ} {V : Set P} {J : ℂ}
    (hΦ : IsMeromorphicOn 𝓘(ℂ, P) Φ V) (hM : Differentiable ℂ M)
    (hcompare : ∀ ν ∈ V, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      M ν * Φ ν = G (kpRankTwoRootGap ν))
    (hregular : l 1 ≤ l 0 →
      (¬ ∀ x : Ideles K, ((kpGaussRootCharacter n χ).onIdeles x : ℂ) = ‖x‖ᵢ) →
      ∃ W ∈ 𝓝 (0 : P), ∃ g : P → ℂ, DifferentiableOn ℂ g W ∧ EqOn Φ g (W ∩ V))
    (hV : ∀ ν ∈ V, AnalyticAt ℂ Λ ((n : ℂ) * kpRankTwoRootGap ν)) (hJ : J ≠ 0)
    (hlimit : IsKPAdelicExceptionalCharacter D c ω → ∃ L : ℂ,
      Tendsto (fun ν => Φ ν * (kpRankTwoFiniteRootLFactor n k s Λ ν)⁻¹ * J)
        (𝓝[V] (0 : P)) (𝓝 L)) :
    HasKPRankTwoGaussLocalComparison G σ
      (kpGaussRootCharacter n χ = HeckeCharacter.normPower K 1) := by
  have hMhol : IsHolomorphicOn 𝓘(ℂ, P) M univ :=
    isHolomorphicOn_iff_differentiableOn_scalar.mpr hM.differentiableOn
  have hMmero : IsMeromorphicOn 𝓘(ℂ, P) M univ := by
    refine ⟨isOpen_univ, dense_univ, hMhol, fun x =>
      ⟨univ, isOpen_univ, isConnected_univ, mem_univ x, fun _ => 1, M, ?_,
        ⟨x, mem_univ x, one_ne_zero⟩, hMhol, fun _ _ => one_smul _ _⟩⟩
    exact (differentiableOn_const (1 : ℂ)).mdifferentiableOn
  have hbase : kpGaussRootCharacter n χ = HeckeCharacter.normPower K 1 ↔
      ∀ x : Ideles K, ((kpGaussRootCharacter n χ).onIdeles x : ℂ) = ‖x‖ᵢ := by
    constructor
    · intro h x
      rw [h, HeckeCharacter.normPower_onIdeles, Complex.cpow_one]
    · intro h
      apply HeckeCharacter.ext_onIdeles
      intro x
      rw [h x, HeckeCharacter.normPower_onIdeles, Complex.cpow_one]
  refine ⟨M * Φ, V, ?_, ?_, ?_, ?_⟩
  · simpa only [univ_inter] using hMmero.mul hΦ
  · intro ν hν hνchamber
    exact hcompare ν hν ((kpRankTwoGaussEisensteinChamber_iff hχ hφ hl hroot ν).mp hνchamber)
  · intro hσ hex
    have hlorder : l 1 ≤ l 0 := by
      have hgap := kpGaussRoot_exponent_gap hχ hφ hl hroot (0 : P)
      simp only [Pi.zero_apply, Complex.zero_re, add_zero, map_zero] at hgap
      linarith
    obtain ⟨W, hW, g, hg, heq⟩ := hregular hlorder (fun h => hex (hbase.mpr h))
    exact ⟨W, hW, M * g, hM.differentiableOn.mul hg, fun ν hν =>
      congrArg (M ν * ·) (heq hν)⟩
  · intro _ hex
    have hnorm := hbase.mp hex
    obtain ⟨L, hL⟩ := hlimit ((kpRankTwo_exceptional_iff_rootCharacter_onIdeles hroot).mpr hnorm)
    have hroot0 : ∀ x : Ideles K,
        ((kpGaussRootCharacter n χ).onIdeles x : ℂ) * ‖x‖ᵢ ^ ((n : ℂ) * kpRankTwoRootGap (0 : P)) =
          ‖x‖ᵢ := by
      simpa only [map_zero, mul_zero, Complex.cpow_zero, mul_one] using hnorm
    obtain ⟨C, hC⟩ := bounded_kpRankTwoFiniteWhittaker_mul_rootGap k s hΛ hJ hV hroot0 hL
    let B : ℝ := ‖M 0‖ + 1
    have hB : ‖M 0‖ < B := lt_add_one _
    have hMbound : ∀ᶠ ν in 𝓝[V] (0 : P), ‖M ν‖ < B :=
      (hM.continuous.norm.continuousAt.continuousWithinAt :
        Tendsto (fun ν => ‖M ν‖) (𝓝[V] (0 : P)) (𝓝 ‖M 0‖)).eventually (gt_mem_nhds hB)
    refine ⟨B * C, ?_⟩
    filter_upwards [hMbound, hC] with ν hνM hνC
    calc
      ‖kpRankTwoRootGap ν * (M * Φ) ν‖ = ‖M ν‖ * ‖kpRankTwoRootGap ν * Φ ν‖ := by
        rw [Pi.mul_apply, mul_left_comm, norm_mul]
      _ ≤ B * C := mul_le_mul hνM.le (by simpa only [map_zero, sub_zero] using hνC)
        (norm_nonneg _) (by positivity)

end Langlands.KazhdanPatterson
