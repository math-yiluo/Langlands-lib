import Langlands.Shimura.PEL.HarrisNormOneRadialCoefficients
import Langlands.Shimura.PEL.HarrisNormOneBallProfile
import Langlands.Shimura.PEL.HarrisRegularEllipticFormBound
import Langlands.Shimura.Unitary.HarrisBallEllipticMajorant

/-! # Decay on the multiplier-one Harris group -/

noncomputable section

open NumberField MeasureTheory
open Langlands.Analysis Langlands.Archimedean Langlands.FiniteVectors
open scoped Classical InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)
  (P : RealRepresentation.{u,v,w,h} D C)
  {J : Type} [Fintype J] [DecidableEq J] (re : (E →+* ℝ) ≃ J)

local notation "n" => (r + 2 : ℕ)
local notation "m" => (r + 1 : ℕ)
local notation "d₀" => C.distinguished
local notation "d" => re d₀
local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne σ
local notation "H" => HarrisUnitaryGroup n J d
local notation "K" => harrisUnitaryCompact n J d
local notation "V" => P.finitePart.toSubmodule
local notation "j" => P.finitePart.toSubmodule.subtype
local notation "U" => harrisUnitaryChartAction D C P re
local notation "boost" => harrisBallBoost J d r
local notation "e" => (D.harrisNormOneGroupChart C).trans (harrisUnitaryReindex re d₀)
local notation "κ" => (harrisUnitaryCompactReindex re d₀).symm
local notation "ℓ" => (harrisNormOnePairInclusion D C).groupHom

omit [Fintype J] in
private theorem chartAction_compact (k : K) (x : V) :
    U k.val x.val = (P.compactAction (ℓ (κ k)) x).val := by
  change P.action ((D.harrisNormOneGroupChart C).symm
    ((harrisUnitaryReindex re d₀).symm k.val)).val.val x.val = _
  rw [← harrisUnitaryCompactReindex_symm_val re d₀, D.harrisNormOneGroupChart_symm_compact]
  rfl

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem exists_chart_compact_mul_boost_mul (g : H) :
    ∃ k₁ k₂ : K, g = k₁.val * boost (harrisBallRadius (harrisUnitaryBallOrbit g)) * k₂.val := by
  let z := harrisUnitaryBallOrbit g
  let s := harrisBallSection J d z
  have hg : g • harrisBallOrigin m = z := rfl
  have hs : s • harrisBallOrigin m = z := harrisBallSection_smul_origin z
  have hk : s⁻¹ * g ∈ K := by
    rw [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff,
      mul_smul, hg, ← hs, inv_smul_smul]
  obtain ⟨k₁, k₂, he⟩ :
      ∃ k₁ k₂ : K, s = k₁.val * boost (harrisBallRadius z) * k₂.val :=
    exists_harrisBallSection_eq_compact_mul_boost_mul_compact z
  refine ⟨k₁, k₂ * ⟨s⁻¹ * g, hk⟩, ?_⟩
  rw [Subgroup.coe_mul, ← mul_assoc, ← he, mul_inv_cancel_left]

private theorem norm_inner_le_basis_sum {X Y W : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {s t : Type*} [Fintype s] [Fintype t]
    (b : OrthonormalBasis s ℂ X) (c : OrthonormalBasis t ℂ Y)
    (L : X →ₗ[ℂ] W) (R : Y →ₗ[ℂ] W) (x : X) (y : Y) :
    ‖⟪L x, R y⟫_ℂ‖ ≤ (‖x‖ * ‖y‖) * ∑ i, ∑ k, ‖⟪L (b i), R (c k)⟫_ℂ‖ := by
  have he : ⟪L x, R y⟫_ℂ =
      ∑ i, ∑ k, (star ⟪b i, x⟫_ℂ * ⟪c k, y⟫_ℂ) * ⟪L (b i), R (c k)⟫_ℂ := by
    calc
      _ = ⟪L (∑ i, ⟪b i, x⟫_ℂ • b i), R (∑ k, ⟪c k, y⟫_ℂ • c k)⟫_ℂ := by
        rw [b.sum_repr' x, c.sum_repr' y]
      _ = _ := by
        simp only [map_sum, map_smul, sum_inner, inner_sum,
          inner_smul_left, inner_smul_right, starRingEnd_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ac_rfl
  rw [he, Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ k, ‖(star ⟪b i, x⟫_ℂ * ⟪c k, y⟫_ℂ) * ⟪L (b i), R (c k)⟫_ℂ‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ _ := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
      have hx : ‖⟪b i, x⟫_ℂ‖ ≤ ‖x‖ := by
        simpa only [b.orthonormal.norm_eq_one i, one_mul] using norm_inner_le_norm (b i) x
      have hy : ‖⟪c k, y⟫_ℂ‖ ≤ ‖y‖ := by
        simpa only [c.orthonormal.norm_eq_one k, one_mul] using norm_inner_le_norm (c k) y
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hx hy (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

variable {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}

set_option maxHeartbeats 850000 in
/-- The matrix coefficient decays with an exponent strictly beyond the
normalizing radial exponent, uniformly over both compact factors. -/
theorem exists_exp_decay_harrisUnitaryChartAction
    (hχ : HasCentralCharacter σ P.linearAction χ) (μ : Measure G₁) [Measure.IsHaarMeasure μ]
    (hP : P.IsDiscreteSeries μ) (x y : V) :
    ∃ ε > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ g : H, ‖⟪x.val, U g y.val⟫_ℂ‖ ≤
      M * Real.exp (-((m : ℝ) + ε) * harrisBallRadius (harrisUnitaryBallOrbit g)) := by
  let X := orbitSubrepresentation P.compactAction x
  let Y := orbitSubrepresentation P.compactAction y
  let : FiniteDimensional ℂ X.toSubmodule := P.isGKModule.1 x
  let : FiniteDimensional ℂ Y.toSubmodule := P.isGKModule.1 y
  let bx := stdOrthonormalBasis ℂ X.toSubmodule
  let by' := stdOrthonormalBasis ℂ Y.toSubmodule
  let f (i : Fin (Module.finrank ℂ X.toSubmodule)) (l : Fin (Module.finrank ℂ Y.toSubmodule)) :=
    harrisBallNormalizedCoefficientMap U j (by' l).val (bx i).val
  let Z : ℝ → ℂ := ∑ i, ∑ l, fun t => (‖f i l t‖ : ℂ)
  have hZ : Z ∈ halfLineExponentialDecaySubmodule := by
    refine halfLineExponentialDecaySubmodule.sum_mem fun i _ =>
      halfLineExponentialDecaySubmodule.sum_mem fun l _ => ?_
    obtain ⟨ε, hε, B, hB, h⟩ :=
      hasHalfLineExponentialDecay_harrisNormOneRadialCoefficient D C P re hχ μ hP
        (bx i).val (by' l).val
    exact ⟨ε, hε, B, hB, fun t ht => by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h t ht⟩
  obtain ⟨ε, hε, B, hB, hZdecay⟩ := hZ
  have hS (t : ℝ) (ht : 1 ≤ t) : (∑ i, ∑ l, ‖f i l t‖) ≤ B * Real.exp (-ε * t) := by
    have h := hZdecay t ht
    simpa only [Z, Finset.sum_apply, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)] using h
  have hU (g : H) (u v : P.Space) : ⟪U g u, U g v⟫_ℂ = ⟪u, v⟫_ℂ :=
    hP.1 ((e).symm g).val u v
  have hUn (g : H) (u : P.Space) : ‖U g u‖ = ‖u‖ := by
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), hU]
  have hmul (g h : H) (u : P.Space) : U (g * h) u = U g (U h u) := by
    rw [map_mul]
    rfl
  have hleft (g : H) (u v : P.Space) : ⟪u, U g v⟫_ℂ = ⟪U g⁻¹ u, v⟫_ℂ := by
    have hc : U g (U g⁻¹ u) = u := by rw [← hmul, mul_inv_cancel, map_one]; rfl
    simpa only [hc] using hU g (U g⁻¹ u) v
  have hbound (k₁ k₂ : K) (t : ℝ) (ht : 1 ≤ t) :
      ‖⟪x.val, U (k₁.val * boost t * k₂.val) y.val⟫_ℂ‖ ≤
        (‖x.val‖ * ‖y.val‖ * B) * Real.exp (-((m : ℝ) + ε) * t) := by
    let x' : X.toSubmodule := ⟨P.compactAction (ℓ (κ k₁⁻¹)) x,
      X.apply_mem_toSubmodule _ (self_mem_orbitSpan _ _)⟩
    let y' : Y.toSubmodule := ⟨P.compactAction (ℓ (κ k₂)) y,
      Y.apply_mem_toSubmodule _ (self_mem_orbitSpan _ _)⟩
    have hx : x'.val.val = U k₁.val⁻¹ x.val := (chartAction_compact D C P re k₁⁻¹ x).symm
    have hy : y'.val.val = U k₂.val y.val := (chartAction_compact D C P re k₂ y).symm
    have hxn : ‖x'‖ = ‖x.val‖ := by change ‖x'.val.val‖ = _; rw [hx, hUn]
    have hyn : ‖y'‖ = ‖y.val‖ := by change ‖y'.val.val‖ = _; rw [hy, hUn]
    rw [hmul, hmul, hleft, ← hx, ← hy]
    let L : X.toSubmodule →ₗ[ℂ] P.Space := (j).comp X.toSubmodule.subtype
    let R : Y.toSubmodule →ₗ[ℂ] P.Space := (U (boost t)).toLinearMap.comp ((j).comp Y.toSubmodule.subtype)
    have hsum : ‖⟪x'.val.val, U (boost t) y'.val.val⟫_ℂ‖ ≤
        (‖x.val‖ * ‖y.val‖) * ∑ i, ∑ l, ‖⟪(bx i).val.val, U (boost t) (by' l).val.val⟫_ℂ‖ := by
      let S := ∑ i, ∑ l, ‖⟪(bx i).val.val, U (boost t) (by' l).val.val⟫_ℂ‖
      calc
        _ ≤ (‖x'‖ * ‖y'‖) * S := norm_inner_le_basis_sum bx by' L R x' y'
        _ = _ := congrArg (fun a : ℝ => a * S) (congrArg₂ (· * ·) hxn hyn)
    have hPair (i l) :
        ‖⟪(bx i).val.val, U (boost t) (by' l).val.val⟫_ℂ‖ = Real.exp (-(m : ℝ) * t) * ‖f i l t‖ := by
      have hf : f i l t = (Real.exp ((m : ℝ) * t) : ℂ) *
          ⟪U (boost t) (by' l).val.val, (bx i).val.val⟫_ℂ :=
        harrisBallNormalizedCoefficientMap_apply U j (bx i).val (by' l).val t
      rw [hf]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
        ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
      exact norm_inner_symm _ _
    calc
      _ ≤ (‖x.val‖ * ‖y.val‖) * ∑ i, ∑ l, ‖⟪(bx i).val.val, U (boost t) (by' l).val.val⟫_ℂ‖ := hsum
      _ = (‖x.val‖ * ‖y.val‖ * Real.exp (-(m : ℝ) * t)) * ∑ i, ∑ l, ‖f i l t‖ := by
        simp only [hPair, Finset.mul_sum, mul_assoc]
      _ ≤ (‖x.val‖ * ‖y.val‖ * Real.exp (-(m : ℝ) * t)) * (B * Real.exp (-ε * t)) :=
        mul_le_mul_of_nonneg_left (hS t ht) (by positivity)
      _ = _ := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 3
        ring
  let C₀ := ‖x.val‖ * ‖y.val‖
  let M := C₀ * B + C₀ * Real.exp ((m : ℝ) + ε)
  refine ⟨ε, hε, M, by positivity, fun g => ?_⟩
  let t := harrisBallRadius (harrisUnitaryBallOrbit g)
  obtain ⟨k₁, k₂, hk⟩ := exists_chart_compact_mul_boost_mul D C re g
  by_cases ht : 1 ≤ t
  · conv_lhs => rw [hk]
    exact (hbound k₁ k₂ t ht).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Real.exp_nonneg _))
  · have hsmall : 1 ≤ Real.exp ((m : ℝ) + ε) * Real.exp (-((m : ℝ) + ε) * t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have h : 0 ≤ (((m : ℝ) + ε) * (1 - t)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge ht)))
      linarith
    calc
      _ ≤ C₀ := by simpa only [C₀, hUn] using norm_inner_le_norm x.val (U g y.val)
      _ ≤ C₀ * (Real.exp ((m : ℝ) + ε) * Real.exp (-((m : ℝ) + ε) * t)) :=
        le_mul_of_one_le_right (by positivity) hsmall
      _ = (C₀ * Real.exp ((m : ℝ) + ε)) * Real.exp (-((m : ℝ) + ε) * t) :=
        (mul_assoc C₀ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_nonneg _)

private theorem exp_decay_le_sq_log_weight {ρ ε t s : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε)
    (ht : 0 ≤ t) (hs : 1 ≤ s) (hse : s ≤ Real.exp t) :
    Real.exp (-(ρ + ε) * t) ≤
      ((max 1 (2 / ε)) ^ 2 * 5) * ((s ^ 2) ^ (-(ρ / 2)) *
        (1 + Real.log (s ^ 2)) ^ (-(2 : ℝ))) := by
  let B := max 1 (2 / ε)
  let c := s ^ 2
  have hB : 1 ≤ B := le_max_left _ _
  have hc : 1 ≤ c := by dsimp [c]; nlinarith
  have hcp : 0 < c := zero_lt_one.trans_le hc
  have hp : 0 < 1 + Real.log c := by linarith [Real.log_nonneg hc]
  have hlog : Real.log c ≤ 2 * t := by
    change Real.log (s ^ 2) ≤ 2 * t
    rw [Real.log_pow]
    have h := Real.log_le_log (zero_lt_one.trans_le hs) hse
    rw [Real.log_exp] at h
    exact_mod_cast mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  have hpow : c ^ (ρ / 2) ≤ Real.exp (ρ * t) := by
    rw [Real.rpow_def_of_pos hcp, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_right hlog (div_nonneg hρ (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [h, show (2 * t) * (ρ / 2) = ρ * t by ring]
  have hlin : 1 + 2 * t ≤ B * (1 + ε * t) := by
    have htwo : 2 ≤ B * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
    nlinarith only [hB, mul_le_mul_of_nonneg_right htwo ht]
  have hpoly : (1 + 2 * t) ^ 2 ≤ (B ^ 2 * 5) * Real.exp (ε * t) := by
    have he := Real.pow_div_factorial_le_exp (ε * t) (mul_nonneg hε.le ht) 2
    norm_num [Nat.factorial_succ] at he
    have hexp : 1 + ε * t ≤ Real.exp (ε * t) := by
      simpa only [add_comm 1 (ε * t)] using Real.add_one_le_exp (ε * t)
    have hsmall : (1 + ε * t) ^ 2 ≤ 5 * Real.exp (ε * t) := by
      have hone := (Real.one_le_exp_iff).mpr (mul_nonneg hε.le ht)
      nlinarith only [he, hexp, hone]
    calc
      _ ≤ (B * (1 + ε * t)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
      _ = B ^ 2 * (1 + ε * t) ^ 2 := mul_pow _ _ _
      _ ≤ B ^ 2 * (5 * Real.exp (ε * t)) := mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
      _ = _ := by ring
  change Real.exp (-(ρ + ε) * t) ≤ (B ^ 2 * 5) * (c ^ (-(ρ / 2)) * (1 + Real.log c) ^ (-(2 : ℝ)))
  rw [Real.rpow_neg hcp.le, Real.rpow_neg hp.le, Real.rpow_two, ← mul_inv, ← div_eq_mul_inv]
  apply (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hcp _) (sq_pos_of_pos hp))).mpr
  calc
    _ ≤ Real.exp (-(ρ + ε) * t) * (Real.exp (ρ * t) * (1 + 2 * t) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hpow (pow_le_pow_left₀ hp.le (by linarith) 2)
          (sq_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp (-ε * t) * (1 + 2 * t) ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-ε * t) * ((B ^ 2 * 5) * Real.exp (ε * t)) :=
      mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- The multiplier-one coefficient is bounded by the inverse radial power of
the squared last diagonal modulus times an inverse square of its logarithm. -/
theorem exists_harrisNormOneCoefficientPositiveDecay
    (hχ : HasCentralCharacter σ P.linearAction χ) (μ : Measure G₁) [Measure.IsHaarMeasure μ]
    (hP : P.IsDiscreteSeries μ) (x y : V) :
    ∃ B ≥ (0 : ℝ), ∀ g : normOneUnitary σ,
      let s := ‖pointMatrices D C g.val.val d₀ (Fin.last (r + 1)) (Fin.last (r + 1))‖
      ‖⟪x.val, P.action g.val.val y.val⟫_ℂ‖ ≤
        B * ((s ^ 2) ^ (-((m : ℝ) / 2)) * (1 + Real.log (s ^ 2)) ^ (-(2 : ℝ))) := by
  let re₀ := Finite.equivFin (E →+* ℝ)
  let e₁ := (D.harrisNormOneGroupChart C).trans (harrisUnitaryReindex re₀ d₀)
  obtain ⟨ε, hε, B, hB, hdec⟩ := exists_exp_decay_harrisUnitaryChartAction D C P re₀ hχ μ hP x y
  refine ⟨B * ((max 1 (2 / ε)) ^ 2 * 5), by positivity, fun g => ?_⟩
  let g' := e₁ g
  let t := harrisBallRadius (harrisUnitaryBallOrbit g')
  let s := ‖pointMatrices D C g.val.val d₀ (Fin.last (r + 1)) (Fin.last (r + 1))‖
  have hmat : harrisUnitaryComponent (re₀ d₀) g' = pointMatrices D C g.val.val d₀ := by
    change (D.harrisNormOneGroupChart C g).val.val (re₀.symm (re₀ d₀)) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun z => z.val.1.val d₀) (unitaryInclusion_harrisNormOneUnitaryEquiv D C g)
  have hJ : star (harrisUnitaryComponent (re₀ d₀) g') * signatureMatrix n (r + 1) *
      harrisUnitaryComponent (re₀ d₀) g' = signatureMatrix n (r + 1) := by
    rw [hmat]
    change (pointMatrices D C g.val.val d₀).conjTranspose *
      signatureMatrix n (r + 1) * (pointMatrices D C g.val.val d₀) = _
    have hg : multiplier σ g.val.val = 1 := g.property
    simpa [hg] using conjTranspose_pointMatrices_distinguished D C g.val.val
  have hs : Real.cosh t = s := by
    have h := cosh_harrisBallRadius_orbit g' hJ
    rw [hmat] at h
    exact h
  have ht : 0 ≤ t := Real.artanh_nonneg (Real.sqrt_nonneg _)
  have hse : s ≤ Real.exp t := by
    rw [← hs, Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)]
  have hg := hdec g'
  change ‖⟪x.val, P.action (e₁.symm (e₁ g)).val.val y.val⟫_ℂ‖ ≤
    B * Real.exp (-((m : ℝ) + ε) * t) at hg
  rw [ContinuousMulEquiv.symm_apply_apply] at hg
  have hcompare := exp_decay_le_sq_log_weight (ρ := (m : ℝ)) (by positivity) hε ht
    (hs ▸ Real.one_le_cosh t) hse
  simpa only [s, mul_assoc] using hg.trans (mul_le_mul_of_nonneg_left hcompare hB)

end Langlands.Shimura.KottwitzReal
