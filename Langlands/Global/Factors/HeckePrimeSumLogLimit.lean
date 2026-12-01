import Langlands.Automorphic.HeckeUniformizerValueProduct
import Langlands.Global.Factors.SpectralPairLogLimitStatement
import Langlands.Global.Factors.CuspidalPairLogSeries
import Langlands.Global.Factors.CuspidalPairLandauOrders
import Langlands.Global.Factors.CuspidalPairPartialContinuation
import Langlands.Global.Factors.CuspidalPairAbsoluteConvergence
import Langlands.Global.Factors.CuspidalPairPoleProof
import Langlands.Global.Factors.CuspidalNormPowerTwist
import Langlands.Global.Factors.CuspidalUnitaryNormPowerTwist
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Automorphic.ContragredientSphericalSpectrum
import Langlands.Automorphic.AssociatedPresentationSpectrum
import Langlands.Automorphic.RankOneHeckeUnramifiedPresentation
import Langlands.Automorphic.CentralCharacterTopCoefficient
import Langlands.Automorphic.AssociatedCentralCharacter.GoodPlaces

/-!
# Prime sums of unitary Hecke characters near `s = 1`

For a unitary Hecke character `ψ` of a number field `F` and a finite set `S` of finite places,
`primeSum ψ S σ = ∑_{v ∉ S} ψ_v(ϖ_v) q_v^(-σ)`. Outside a finite set of places, this sum divided
by `log (1 / (σ - 1))` tends to `0` or `1` as `σ → 1⁺` (Jacquet–Shalika II, (4.1), for
`GL_1 × GL_1`). The module also contains the elementary estimates used to pass between
logarithmic double series and prime sums. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

open Filter Topology

universe u uV

namespace Langlands.Global

open Langlands.Unramified SpectralPairLog
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation OperatorRealization)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CuspidalPairAbsoluteConvergence CuspidalPairPoles
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

namespace HeckePrimeSum

variable {F : Type u} [Field F] [NumberField F]

/-! ### Elementary estimates -/

theorem residueCard_eq_absNorm (v : FinitePlace F) :
    (residueCard v : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) := by
  exact_mod_cast CuspidalPairEulerConvergence.residueCardinality_eq_absNorm v

theorem two_le_residueCard (v : FinitePlace F) : (2 : ℝ) ≤ residueCard v := by
  exact_mod_cast CuspidalPairEulerConvergence.two_le_residueCardinality v

/-- `∑_v q_v^(-σ)` converges for `σ > 1`. -/
theorem summable_residueCard_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun v : FinitePlace F => (residueCard v : ℝ) ^ (-σ) := by
  simpa only [residueCard_eq_absNorm] using HeckeEulerProduct.summable_absNorm_rpow (K := F) hσ

theorem norm_spectralPoint_ofReal (v : FinitePlace F) (σ : ℝ) :
    ‖RankinSelberg.spectralPoint (residueCard v) σ‖ = (residueCard v : ℝ) ^ (-σ) := by
  have h := CuspidalPairEulerConvergence.norm_spectralPoint v (σ : ℂ)
  rw [Complex.ofReal_re] at h
  exact h

/-- A double series over the places outside `S` and the exponents `m`, whose `(v, m)` term is
bounded by `C (q_v^(-σ))^(m+1)` with `σ > 1`, converges, and its part with `m ≥ 1` is bounded by
`2 C ∑_v q_v^(-2)`. -/
theorem summable_and_norm_sub_le {S : Finset (FinitePlace F)}
    {a : {v : FinitePlace F // v ∉ S} × ℕ → ℂ} {C σ : ℝ} (hC : 0 ≤ C) (hσ : 1 < σ)
    (ha : ∀ x, ‖a x‖ ≤ C * ((residueCard x.1.1 : ℝ) ^ (-σ)) ^ (x.2 + 1)) :
    Summable a ∧ ‖∑' x, a x - ∑' v, a (v, 0)‖ ≤
      2 * C * ∑' v : FinitePlace F, (residueCard v : ℝ) ^ (-2 : ℝ) := by
  classical
  set q : FinitePlace F → ℝ := fun v => (residueCard v : ℝ) with hq
  have hq2 : ∀ v, 2 ≤ q v := two_le_residueCard
  have hq0 : ∀ v, 0 < q v := fun v => by linarith [hq2 v]
  set r : FinitePlace F → ℝ := fun v => q v ^ (-σ) with hr
  have hr0 : ∀ v, 0 ≤ r v := fun v => Real.rpow_nonneg (hq0 v).le _
  have hr_le_inv : ∀ v, r v ≤ (q v)⁻¹ := by
    intro v
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hq2 v]) (by linarith)
  have hr_half : ∀ v, r v ≤ 1 / 2 := fun v =>
    (hr_le_inv v).trans (by rw [one_div]; exact inv_anti₀ (by norm_num) (hq2 v))
  have hr2 : ∀ v, r v ^ 2 ≤ q v ^ (-2 : ℝ) := by
    intro v
    calc r v ^ 2 ≤ ((q v)⁻¹) ^ 2 := pow_le_pow_left₀ (hr0 v) (hr_le_inv v) 2
      _ = q v ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (hq0 v).le, inv_pow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
  have hrs : Summable r := summable_residueCard_rpow hσ
  have hq2s : Summable fun v => q v ^ (-2 : ℝ) := summable_residueCard_rpow (by norm_num)
  have hbound : ∀ x : {v : FinitePlace F // v ∉ S} × ℕ,
      ‖a x‖ ≤ C * r x.1.1 * (1 / 2 : ℝ) ^ x.2 := by
    intro x
    refine (ha x).trans ?_
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr0 _) (hr_half _) _)
      (mul_nonneg hC (hr0 _))
  have hg : Summable fun x : {v : FinitePlace F // v ∉ S} × ℕ =>
      C * r x.1.1 * (1 / 2 : ℝ) ^ x.2 := by
    have h1 : Summable fun v : {v : FinitePlace F // v ∉ S} => C * r v.1 :=
      (hrs.subtype _).mul_left C
    exact h1.mul_of_nonneg summable_geometric_two (fun v => mul_nonneg hC (hr0 _))
      (fun m => by positivity)
  have hsum : Summable a := Summable.of_norm_bounded hg hbound
  have hfib : ∀ v, Summable fun m => a (v, m) := fun v => hsum.prod_factor v
  have h0 : Summable fun v : {v : FinitePlace F // v ∉ S} => a (v, 0) := by
    refine Summable.of_norm_bounded ((hrs.subtype _).mul_left C) fun v => ?_
    simpa using hbound (v, 0)
  have htail_le : ∀ v : {v : FinitePlace F // v ∉ S},
      ‖∑' m, a (v, m + 1)‖ ≤ 2 * C * q v.1 ^ (-2 : ℝ) := by
    intro v
    have hb : ∀ m : ℕ, ‖a (v, m + 1)‖ ≤ C * q v.1 ^ (-2 : ℝ) * (1 / 2 : ℝ) ^ m := by
      intro m
      refine (ha (v, m + 1)).trans ?_
      have hsplit : r v.1 ^ (m + 1 + 1) = r v.1 ^ 2 * r v.1 ^ m := by ring
      change C * r v.1 ^ (m + 1 + 1) ≤ _
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hr2 _) hC)
        (pow_le_pow_left₀ (hr0 _) (hr_half _) _) (pow_nonneg (hr0 _) _)
        (mul_nonneg hC (Real.rpow_nonneg (hq0 _).le _))
    have := tsum_of_norm_bounded (hasSum_geometric_two.mul_left (C * q v.1 ^ (-2 : ℝ))) hb
    linarith
  have htail : Summable fun v : {v : FinitePlace F // v ∉ S} => ∑' m, a (v, m + 1) :=
    Summable.of_norm_bounded ((hq2s.subtype _).mul_left (2 * C)) htail_le
  have hsplit : ∑' x, a x = ∑' v, a (v, 0) + ∑' v, ∑' m, a (v, m + 1) := by
    rw [hsum.tsum_prod' hfib, ← h0.tsum_add htail]
    exact tsum_congr fun v => (hfib v).tsum_eq_zero_add
  refine ⟨hsum, ?_⟩
  rw [hsplit, add_sub_cancel_left]
  have hle := tsum_of_norm_bounded (((hq2s.subtype _).mul_left (2 * C)).hasSum) htail_le
  refine hle.trans ?_
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Summable.tsum_subtype_le (fun v => q v ^ (-2 : ℝ)) _
    (fun v => Real.rpow_nonneg (hq0 v).le _) hq2s

/-- If `f(σ) / log (1 / (σ - 1))` tends to `c` as `σ → 1⁺` and `g - f` stays bounded, then
`g(σ) / log (1 / (σ - 1))` tends to `c`. -/
theorem tendsto_div_log_of_norm_sub_le {f g : ℝ → ℂ} {c : ℂ} (B : ℝ)
    (hf : Tendsto (fun σ => f σ / (Real.log (1 / (σ - 1)) : ℂ)) (𝓝[>] 1) (𝓝 c))
    (hfg : ∀ᶠ σ in 𝓝[>] (1 : ℝ), ‖g σ - f σ‖ ≤ B) :
    Tendsto (fun σ => g σ / (Real.log (1 / (σ - 1)) : ℂ)) (𝓝[>] 1) (𝓝 c) := by
  have hlog := PairLogAsymptotics.tendsto_log_inv_sub_one
  have h0 : Tendsto (fun σ => (g σ - f σ) / (Real.log (1 / (σ - 1)) : ℂ)) (𝓝[>] 1) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hB : Tendsto (fun σ : ℝ => B / Real.log (1 / (σ - 1))) (𝓝[>] 1) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    refine squeeze_zero' (Eventually.of_forall fun σ => norm_nonneg _) ?_ hB
    filter_upwards [hfg, hlog.eventually_gt_atTop 0] with σ h hpos
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact div_le_div_of_nonneg_right h hpos.le
  have := hf.add h0
  rw [add_zero] at this
  refine this.congr' (Eventually.of_forall fun σ => ?_)
  simp only
  rw [← add_div, add_sub_cancel]

/-! ### Rank-one spectra -/

theorem finiteUniformizerValue_one (v : FinitePlace F) :
    (1 : HeckeCharacter F).finiteUniformizerValue v = 1 :=
  rfl

theorem rankOne_powerTrace_eq [CompactSpace (AdeleQuotient F)]
    {T : CuspidalOperatorRealization F 0} (D : CuspidalSpectralPresentation.{u, uV} T)
    {χ : HeckeCharacter F} (hχ : T.HasCentralCharacter χ) (v : FinitePlace F)
    (hv : v ∉ D.spectralSystem.exceptional) (k : ℕ) :
    D.spectralSystem.powerTrace v hv k = (χ.finiteUniformizerValue v : ℂ) ^ k := by
  unfold SpectralSystem.powerTrace
  rw [Automorphic.RankOneHecke.rankOne_eigenvalues_eq T D χ hχ v hv, Eigenvalues.powerTrace_ofTuple, Fin.sum_univ_one]

/-- `q^(-t₁ i) q^(-t₂ i) q^(-(σ - (t₁ + t₂) i)) = q^(-σ)`. -/
theorem spectralPoint_shift (q : ℕ) (hq : 0 < q) (σ t₁ t₂ : ℝ) :
    (q : ℂ) ^ (-((t₁ : ℂ) * Complex.I)) * (q : ℂ) ^ (-((t₂ : ℂ) * Complex.I)) *
        RankinSelberg.spectralPoint q ((σ : ℂ) + ((-(t₁ + t₂) : ℝ) : ℂ) * Complex.I) =
      RankinSelberg.spectralPoint q σ := by
  unfold RankinSelberg.spectralPoint
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0]
  congr 1
  push_cast
  ring

/-! ### The prime sum -/

/-- The prime sum `∑_{v ∉ S} ψ_v(ϖ_v) q_v^(-σ)` of a Hecke character. -/
def primeSum (ψ : HeckeCharacter F) (S : Finset (FinitePlace F)) (σ : ℝ) : ℂ :=
  ∑' v : {v : FinitePlace F // v ∉ S},
    (ψ.finiteUniformizerValue v.1 : ℂ) * RankinSelberg.spectralPoint (residueCard v.1) σ

/-- **Jacquet–Shalika II, (4.1), for `GL_1 × GL_1`.** For a unitary Hecke character `ψ` there are
a finite set `T₀` of finite places and `c ∈ {0, 1}` such that, for every finite `S ⊇ T₀`, the
prime sum `∑_{v ∉ S} ψ_v(ϖ_v) q_v^(-σ)` divided by `log (1 / (σ - 1))` tends to `c` as
`σ → 1⁺`. -/
theorem exists_tendsto_primeSum (ψ : HeckeCharacter F) (hψ : ψ.IsUnitary) :
    ∃ T₀ : Finset (FinitePlace F), ∃ c : ℕ, ∀ S : Finset (FinitePlace F), T₀ ⊆ S →
      Tendsto (fun σ : ℝ => primeSum ψ S σ / (Real.log (1 / (σ - 1)) : ℂ)) (𝓝[>] 1)
        (𝓝 (c : ℂ)) := by
  classical
  have := compactSpace_adeleQuotient (K := F)
  -- The rank-one realizations of `ψ` and of the trivial character, twisted to be trivial on
  -- the split centre.
  have hcent : ∀ (χ : HeckeCharacter F) (T : CuspidalOperatorRealization F 0) (ω : HeckeCharacter F),
      T.HasCentralCharacter ω → (T.heckeDeterminantTwist χ).HasCentralCharacter (χ * ω) := by
    intro χ T ω hω
    have h : (T.heckeDeterminantTwist χ).HasCentralCharacter (χ ^ (0 + 1) * ω) := by
      change (T.realization.heckeDeterminantTwist _).toFiniteRealization.HasCentralCharacter _
      rw [OperatorRealization.toFiniteRealization_heckeDeterminantTwist]
      exact T.realization.toFiniteRealization.heckeDeterminantTwist_hasCentralCharacter _ ω hω
    simpa only [zero_add, pow_one] using h
  have hunit : ∀ (t : ℝ) (ω : HeckeCharacter F), ω.IsUnitary →
      ∀ a, ‖((HeckeCharacter.normPower F ((t : ℂ) * Complex.I) * ω) a : ℂ)‖ = 1 := by
    intro t ω hω a
    change ‖((HeckeCharacter.normPower F ((t : ℂ) * Complex.I) a * ω a : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, NormPowerTwist.norm_normPower_ofReal_mul_I, hω a, mul_one]
  have h1u : (1 : HeckeCharacter F).IsUnitary := fun a => by
    change ‖((1 : ℂˣ) : ℂ)‖ = 1
    simp
  set T₀ := Automorphic.RankOneHecke.cuspidal ψ with hT₀
  set U₀ := Automorphic.RankOneHecke.cuspidal (1 : HeckeCharacter F) with hU₀
  have hT₀c : T₀.HasCentralCharacter ψ := Automorphic.RankOneHecke.cuspidal_hasCentralCharacter ψ
  have hU₀c : U₀.HasCentralCharacter 1 := Automorphic.RankOneHecke.cuspidal_hasCentralCharacter 1
  obtain ⟨t₁, ht₁⟩ :=
    NormPowerTwist.exists_unitaryNormPower_twist_isTrivialOnSplitCentre T₀ ⟨ψ, hψ, hT₀c⟩
  obtain ⟨t₂, ht₂⟩ :=
    NormPowerTwist.exists_unitaryNormPower_twist_isTrivialOnSplitCentre U₀ ⟨1, h1u, hU₀c⟩
  set χ₁ := HeckeCharacter.normPower F ((t₁ : ℂ) * Complex.I) with hχ₁
  set χ₂ := HeckeCharacter.normPower F ((t₂ : ℂ) * Complex.I) with hχ₂
  set T₁ := T₀.heckeDeterminantTwist χ₁ with hT₁
  set T₂ := U₀.heckeDeterminantTwist χ₂ with hT₂
  have hT₁c : T₁.HasCentralCharacter (χ₁ * ψ) := hcent χ₁ T₀ ψ hT₀c
  have hT₂c : T₂.HasCentralCharacter (χ₂ * 1) := hcent χ₂ U₀ 1 hU₀c
  have hT₁u : HasUnitaryCentralCharacter T₁ := ⟨_, hunit t₁ ψ hψ, hT₁c⟩
  have hT₂u : HasUnitaryCentralCharacter T₂ := ⟨_, hunit t₂ 1 h1u, hT₂c⟩
  have hpres : ∀ T : CuspidalOperatorRealization F 0,
      ∃ Q : CuspidalSpectralPresentation.{u, u} T, HasIrreducibleAdmissibleComponents Q := by
    intro T
    obtain ⟨A, hI, hA⟩ := Automorphic.cuspidalIrreducibleAdmissibleFiniteSliceExistence F 0 T
    obtain ⟨Q, hQ⟩ := T.exists_presentation_of_finiteSlice A hI hA
    exact Q.exists_small hQ
  obtain ⟨Q₁, hQ₁⟩ := hpres T₁
  obtain ⟨Q₂, hQ₂⟩ := hpres T₂
  have hasym : CuspidalPairLogAsymptoticsAt.{u, u} F :=
    CuspidalPairLandauOrders.landauAsymptoticsReduction cuspidalPairAbsoluteConvergence F
      ((CuspidalPairPartialContinuation.partialPairContinuationReduction
        cuspidalPairAbsoluteConvergence).1 CuspidalPairPoles.cuspidalPairPole F)
  set θ : ℝ := -(t₁ + t₂) with hθ
  -- The logarithmic Euler terms of the pair are `ψ_v(ϖ_v)^k q_v^(-kσ) / k`.
  have hterm : ∀ (S : Finset (FinitePlace F)) (hS₁ : Q₁.exceptional ⊆ S)
      (hS₂ : Q₂.exceptional ⊆ S) (x : {v : FinitePlace F // v ∉ S} × ℕ) (σ : ℝ),
      logEulerTerm Q₁ Q₂ hS₁ hS₂ x.1 x.2 ((σ : ℂ) + θ * Complex.I) =
        (ψ.finiteUniformizerValue x.1.1 : ℂ) ^ (x.2 + 1) *
          RankinSelberg.spectralPoint (residueCard x.1.1) σ ^ (x.2 + 1) / ((x.2 : ℂ) + 1) := by
    intro S hS₁ hS₂ x σ
    obtain ⟨⟨v, hv⟩, m⟩ := x
    unfold logEulerTerm
    rw [rankOne_powerTrace_eq Q₁ hT₁c, rankOne_powerTrace_eq Q₂ hT₂c,
      HeckeCharacter.finiteUniformizerValue_mul, HeckeCharacter.finiteUniformizerValue_mul,
      Units.val_mul, Units.val_mul, NormPowerTwist.finiteUniformizerValue_normPower,
      NormPowerTwist.finiteUniformizerValue_normPower]
    have hq : 0 < CuspidalPairFunctionalEquation.residueCardinality v := by
      have := CuspidalPairEulerConvergence.two_le_residueCardinality v
      omega
    have hsh := spectralPoint_shift _ hq σ t₁ t₂
    change _ = _ * RankinSelberg.spectralPoint
      (CuspidalPairFunctionalEquation.residueCardinality v) σ ^ (m + 1) / _
    rw [← hsh]
    simp only [finiteUniformizerValue_one, Units.val_one, mul_one]
    ring
  have hreduce : ∀ (S : Finset (FinitePlace F)) (hS₁ : Q₁.exceptional ⊆ S)
      (hS₂ : Q₂.exceptional ⊆ S) (c : ℂ),
      Tendsto (fun σ : ℝ => (∑' x : {v : FinitePlace F // v ∉ S} × ℕ,
          logEulerTerm Q₁ Q₂ hS₁ hS₂ x.1 x.2 ((σ : ℂ) + θ * Complex.I)) /
          (Real.log (1 / (σ - 1)) : ℂ)) (𝓝[>] 1) (𝓝 c) →
      Tendsto (fun σ : ℝ => primeSum ψ S σ / (Real.log (1 / (σ - 1)) : ℂ)) (𝓝[>] 1)
        (𝓝 c) := by
    intro S hS₁ hS₂ c hc
    refine tendsto_div_log_of_norm_sub_le
      (2 * 1 * ∑' v : FinitePlace F, (residueCard v : ℝ) ^ (-2 : ℝ)) hc ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ' : (1 : ℝ) < σ := hσ
    have hbd : ∀ x : {v : FinitePlace F // v ∉ S} × ℕ,
        ‖logEulerTerm Q₁ Q₂ hS₁ hS₂ x.1 x.2 ((σ : ℂ) + θ * Complex.I)‖ ≤
          1 * ((residueCard x.1.1 : ℝ) ^ (-σ)) ^ (x.2 + 1) := by
      intro x
      rw [hterm S hS₁ hS₂ x σ, norm_div, norm_mul, norm_pow, norm_pow, norm_spectralPoint_ofReal,
        show ‖(ψ.finiteUniformizerValue x.1.1 : ℂ)‖ = 1 from hψ _, one_pow, one_mul]
      have h1 : (1 : ℝ) ≤ ‖((x.2 : ℂ) + 1)‖ := by
        rw [show ((x.2 : ℂ) + 1) = ((x.2 + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        exact_mod_cast Nat.succ_pos _
      exact div_le_self (by positivity) h1
    obtain ⟨-, hle⟩ := summable_and_norm_sub_le zero_le_one hσ' hbd
    have hp : primeSum ψ S σ = ∑' v : {v : FinitePlace F // v ∉ S},
        logEulerTerm Q₁ Q₂ hS₁ hS₂ v 0 ((σ : ℂ) + θ * Complex.I) := by
      unfold primeSum
      refine tsum_congr fun v => (Eq.trans ?_ (hterm S hS₁ hS₂ (v, 0) σ).symm)
      simp
    rw [norm_sub_rev, hp]
    exact hle
  refine ⟨Q₁.exceptional ∪ Q₂.exceptional, ?_⟩
  by_cases hsp : θ = 0 ∧ ∃ hrt : (0 : ℕ) = 0,
      OperatorRealization.IsContragredientOf (n := 0 + 1) (hrt ▸ T₁.realization) T₂.realization
  · refine ⟨1, fun S hS => ?_⟩
    have hS₁ : Q₁.exceptional ⊆ S := Finset.subset_union_left.trans hS
    have hS₂ : Q₂.exceptional ⊆ S := Finset.subset_union_right.trans hS
    have h := (hasym 0 0 T₁ T₂ hT₁u hT₂u ht₁ ht₂ Q₁ Q₂ hQ₁ hQ₂ S hS₁ hS₂ θ).1 hsp
    rw [Nat.cast_one]
    exact hreduce S hS₁ hS₂ 1 h
  · refine ⟨0, fun S hS => ?_⟩
    have hS₁ : Q₁.exceptional ⊆ S := Finset.subset_union_left.trans hS
    have hS₂ : Q₂.exceptional ⊆ S := Finset.subset_union_right.trans hS
    have h := (hasym 0 0 T₁ T₂ hT₁u hT₂u ht₁ ht₂ Q₁ Q₂ hQ₁ hQ₂ S hS₁ hS₂ θ).2 hsp
    rw [Nat.cast_zero]
    exact hreduce S hS₁ hS₂ 0 h

end HeckePrimeSum

end Langlands.Global
