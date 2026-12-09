import Langlands.Representation.RealReductive.UnitaryExponentialIdentityLimit
import Langlands.Representation.RealReductive.UnitaryIdentityCentralizerMeasure
import Langlands.Representation.RealReductive.UnitaryRankOneCollisionLimit
import Langlands.Representation.RealReductive.UnitaryRankOneCompactMass
import Langlands.Representation.RealReductive.UnitaryDefiniteCollisionLimit
import Langlands.Representation.RealReductive.UnitaryCartan.MeasureTransport

/-!
# The group orbital derivative at the identity of a unitary factor of signature (1,1)
-/

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ENNReal Matrix.Norms.Operator NNReal Topology

namespace Langlands.RealReductive

noncomputable section

section IdentityMeasure

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

/-- The identity centralizer measure, pushed to the ambient group and
rescaled to trace density one. -/
def OrbitMeasures.identityTraceOneMeasure {μ : Measure (productUnitaryGroup ι n p)} {c : ℝ}
    (M : OrbitMeasures ι n p μ (torusPoint ι n p 0) c) (hc : 0 < c) :
    Measure (productUnitaryGroup ι n p) :=
  let k : ℝ≥0 := ⟨c, hc.le⟩
  k⁻¹ • M.centralizer.map unitaryIdentityCentralizerEquiv

end IdentityMeasure

variable {ι : Type*} [Unique ι] [Fintype ι] [DecidableEq ι]

local notation "sig" => (fun _ : ι => 1)
local notation "definite" => definiteSignature ι 2
local notation "K" => productUnitaryGroup ι 2 definite
local notation "G" => productUnitaryGroup ι 2 sig
local notation "A" => ProductMatrices ι 2
local notation "Angles" => TorusAngles ι 2
local notation "z" => torusPoint ι 2 sig (0 : Angles)
local notation "D" => collisionDerivative ι 2 (0 : Angles)

/-- In rank one the compact form quotient at the identity has mass \(2\pi\). -/
theorem CompactFormMeasures.volume_rankOne_zero {c : ℝ} (hc : 0 < c)
    (N : CompactFormMeasures ι 2 (0 : Angles) c) : N.volume = 2 * Real.pi := by
  let e : _ ≃ₜ* K := unitaryIdentityCentralizerEquiv
  let η : Measure K := N.centralizer.map e
  let : IsHaarMeasure N.centralizer := N.haar
  let : IsHaarMeasure η := e.isHaarMeasure_map N.centralizer
  have hZ : centralizerLie ι 2 definite (unitaryMatrices ι 2 definite
      (torusPoint ι 2 definite 0)) = unitaryLie ι 2 definite := by
    rw [show torusPoint ι 2 definite 0 = 1 from (torusPointHom ι 2 definite).map_one,
      show unitaryMatrices ι 2 definite (1 : K) = 1 from rfl]
    ext X
    rw [mem_centralizerLie_iff_mem_unitaryLie, and_iff_left (Commute.one_right X)]
  have hV : (centralizerLie ι 2 definite (unitaryMatrices ι 2 definite
      (torusPoint ι 2 definite 0))).map (AlgEquiv.refl : A ≃ₐ[ℝ] A).toLinearMap =
      unitaryLie ι 2 definite := by
    rw [hZ]
    exact Submodule.map_id _
  have hd : HasTraceDensity ι 2 η (unitaryMatrices ι 2 definite) (unitaryLie ι 2 definite) c :=
    N.density.map_of_algEquiv e.toHomeomorph AlgEquiv.refl hV (fun _ => rfl) (fun _ _ => rfl)
  have hη := toReal_univ_rankOne_definite η hc hd
  have hu : η univ = N.centralizer univ := by
    change (N.centralizer.map e.toHomeomorph) univ = _
    rw [e.toHomeomorph.measurableEmbedding.map_apply, preimage_univ]
  rw [CompactFormMeasures.volume, ← hu, ← measureReal_def, hη, N.toReal_torus_univ,
    Fintype.card_unique, one_mul, unitaryRankOneCompactMass]
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  field_simp

omit [DecidableEq ι] in
private theorem noncompactCollisionCount_rankOne_zero :
    noncompactCollisionCount ι 2 sig (0 : Angles) = 1 := by
  suffices (Finset.univ.filter fun r : ι × Fin 2 × Fin 2 =>
      r.2.1.val < sig r.1 ∧ sig r.1 ≤ r.2.2.val ∧
        circlePoint ((0 : Angles) (r.1, r.2.1)) = circlePoint ((0 : Angles) (r.1, r.2.2))) =
        {(default, 0, 1)} by
    rw [noncompactCollisionCount, this, Finset.card_singleton]
  ext ⟨i, a, b⟩
  obtain rfl : i = default := Subsingleton.elim _ _
  fin_cases a <;> fin_cases b <;> simp

private theorem weylRatio_rankOne_zero :
    weylRatio ι 2 sig (0 : Angles) = 1 / 2 := by
  have hC : complexStabilizer ι 2 (0 : Angles) = Finset.univ := by
    simp [complexStabilizer]
  have hR : realStabilizer ι 2 sig (0 : Angles) = {1} := by
    ext w
    simp only [realStabilizer, hC, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hw
      funext i
      ext k
      have h := hw i k
      change (w i k).val < 1 ↔ k.val < 1 at h
      change (w i k).val = k.val
      have hm := (w i k).isLt
      have hk := k.isLt
      omega
    · rintro rfl
      simp
  rw [weylRatio, hC, hR, Finset.card_singleton, Finset.card_univ,
    Fintype.card_congr (Equiv.funUnique ι (Equiv.Perm (Fin 2))),
    Fintype.card_perm, Fintype.card_fin]
  norm_num

private theorem collisionDerivative_lieVandermonde_rankOne_zero :
    D unitaryLieVandermonde (0 : Angles) = 2 * Complex.I := by
  let L := unitaryRankOneCartanLine (ι := ι)
  have hV : Differentiable ℝ (unitaryLieVandermonde (ι := ι) (n := 2)) := by
    unfold unitaryLieVandermonde
    simp only [Fin.prod_univ_two, Fin.zero_lt_one,
      lt_self_iff_false, not_lt_zero, ite_true, ite_false, mul_one, one_mul]
    fun_prop
  have hd : HasDerivAt (fun t => unitaryLieVandermonde (L t))
      (D unitaryLieVandermonde 0) 0 := by
    rw [collisionDerivative_rankOne_zero, ← L.map_zero]
    exact (hV (L 0)).hasFDerivAt.comp_hasDerivAt 0 L.toContinuousLinearMap.hasDerivAt
  have h₀ : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
    Complex.ofRealCLM.hasDerivAt
  have h₁ : HasDerivAt (fun t => unitaryLieVandermonde (L t)) (2 * Complex.I) 0 := by
    simpa only [L, unitaryLieVandermonde_rankOneCartanLine, mul_one]
      using (h₀.const_mul 2).mul_const Complex.I
  exact hd.unique h₁

/-- The Lie integral and its derivatives at rank one have the normalization
required by exponential descent at the group identity. -/
theorem hasUnitaryLieOrbitalIdentityLimit_rankOne (μ : Measure G) [IsHaarMeasure μ]
    {c : ℝ} (hc : 0 < c) (Mz : OrbitMeasures ι 2 sig μ z c)
    (N : CompactFormMeasures ι 2 (0 : Angles) c) :
    HasUnitaryLieOrbitalIdentityLimit μ c Mz N := by
  intro F hF hS
  let η : Measure G := Mz.centralizer.map unitaryIdentityCentralizerEquiv
  let k : ℝ≥0 := ⟨c, hc.le⟩
  have hk : k ≠ 0 := fun h => hc.ne' (congrArg NNReal.toReal h)
  let η₁ := Mz.identityTraceOneMeasure hc
  let : IsHaarMeasure Mz.centralizer := Mz.haar
  let : IsHaarMeasure η := unitaryIdentityCentralizerEquiv.isHaarMeasure_map Mz.centralizer
  let : IsHaarMeasure η₁ := IsHaarMeasure.nnreal_smul η (inv_ne_zero hk)
  have hη₁ := Mz.hasTraceDensity_map_identityCentralizer.nnreal_smul k⁻¹
  change HasTraceDensity ι 2 η₁ (unitaryMatrices ι 2 sig) (unitaryLie ι 2 sig)
    (c⁻¹ * c) at hη₁
  rw [inv_mul_cancel₀ hc.ne'] at hη₁
  have hη : η = k • η₁ := by
    change η = k • k⁻¹ • η
    rw [smul_smul, mul_inv_cancel₀ hk, one_smul]
  have hμ : μ = Mz.quotient univ • (k : ℝ≥0∞) • η₁ := by
    exact Mz.measure_eq_smul_map_identityCentralizer.trans (congrArg (Mz.quotient univ • ·) hη)
  let Φ := unitaryWeightedLieOrbital η₁ F
  let Q : ℝ := (Mz.quotient univ).toReal
  let b : ℝ := Q / (2 * Real.pi) ^ 2
  let R : Set Angles := unitaryLieRegularAngles
  have hR : {θ : Angles | unitaryLieVandermonde θ ≠ 0} = R :=
    Set.ext fun θ => (mem_unitaryLieRegularAngles_iff_vandermonde_ne_zero θ).symm
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΦ : unitaryNormalizedLieOrbital μ c F = b • Φ := by
    funext θ
    simp only [unitaryNormalizedLieOrbital, unitaryWeightedLieOrbital, Φ,
      unitaryLieTorusOrbitGroupIntegral, hμ, Fintype.card_unique, one_mul,
      integral_smul_measure, Pi.smul_apply,
      Complex.real_smul, b, Q, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [show (k : ℝ≥0∞).toReal = c from ENNReal.coe_toReal k]
    field_simp [hπ, Complex.ofReal_ne_zero.mpr hc.ne']
  have he (j : ℕ) {θ : Angles} (hθ : θ ∈ R) :
      iteratedFDeriv ℝ j (unitaryNormalizedLieOrbital μ c F) θ =
        b • iteratedFDeriv ℝ j Φ θ := by
    rw [hΦ]
    exact iteratedFDeriv_const_smul_apply
      ((contDiffAt_unitaryWeightedLieOrbital η₁ hF hS hθ).of_le (by simp))
  dsimp only
  rw [hR]
  constructor
  · intro j _
    obtain ⟨B, -, hB⟩ := exists_iteratedFDeriv_bound_unitaryWeightedLieOrbital η₁ hF hS
      zero_le_one j
    refine ⟨‖b‖ * B, eventually_map.mpr ?_⟩
    have hball : ∀ᶠ θ in 𝓝[R] 0, θ ∈ Metric.ball (0 : Angles) 1 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : Angles) zero_lt_one)
    filter_upwards [eventually_mem_nhdsWithin, hball] with θ hθ hb
    rw [he j hθ, norm_smul]
    have hθ₁ : ‖θ‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hb
    exact mul_le_mul_of_nonneg_left (hB θ hθ hθ₁.le) (norm_nonneg _)
  · have hlim := tendsto_unitaryRankOneCollisionLimit η₁ hη₁ hF hS
    have hD : D (unitaryNormalizedLieOrbital μ c F) =ᶠ[𝓝[R] 0] fun θ => b • D Φ θ := by
      filter_upwards [eventually_mem_nhdsWithin] with θ hθ
      unfold collisionDerivative
      rw [he _ hθ, _root_.smul_apply]
    have hconst : b • unitaryRankOneCollisionLimit F =
        (-1 : ℂ) ^ noncompactCollisionCount ι 2 sig 0 * (weylRatio ι 2 sig 0 : ℂ) *
          D unitaryLieVandermonde 0 * (N.volume : ℂ) * Q * F 0 := by
      rw [unitaryRankOneCollisionLimit, noncompactCollisionCount_rankOne_zero,
        weylRatio_rankOne_zero, collisionDerivative_lieVandermonde_rankOne_zero,
        N.volume_rankOne_zero hc]
      simp only [Complex.real_smul, b, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
      field_simp [hπ]
    rw [← hconst]
    exact (tendsto_const_nhds.smul hlim).congr' hD.symm

/-- The group orbital derivative limit at zero angles for a singleton product
of signature \((1,1)\). -/
theorem unitaryOrbitalDerivativeLimit_rankOne_at_zero (μ : Measure G) [IsHaarMeasure μ]
    {c : ℝ} (hc : 0 < c) {f : G → ℂ} (hf : IsTestFunction ι 2 sig f)
    (Mz : OrbitMeasures ι 2 sig μ z c) (N : CompactFormMeasures ι 2 (0 : Angles) c) :
    ∃ Φ : Angles → ℂ,
      (∀ θ, vandermonde ι 2 θ ≠ 0 → ∀ M : OrbitMeasures ι 2 sig μ (torusPoint ι 2 sig θ) c,
        Φ θ = vandermonde ι 2 θ * Langlands.TraceFormula.orbitalIntegral
          (torusPoint ι 2 sig θ) M.quotient f) ∧
      ContDiffOn ℝ ∞ Φ {θ | vandermonde ι 2 θ ≠ 0} ∧
      D (vandermonde ι 2) 0 ≠ 0 ∧
      Tendsto (D Φ) (𝓝[{θ | vandermonde ι 2 θ ≠ 0}] 0)
        (𝓝 ((-1 : ℂ) ^ noncompactCollisionCount ι 2 sig 0 * (weylRatio ι 2 sig 0 : ℂ) *
          D (vandermonde ι 2) 0 * (N.volume : ℂ) *
          Langlands.TraceFormula.orbitalIntegral z Mz.quotient f)) :=
  unitaryOrbitalDerivativeLimit_at_zero_of_unitaryLieOrbitalIdentityLimit μ hc hf Mz N
    (hasUnitaryLieOrbitalIdentityLimit_rankOne μ hc Mz N)

end

end Langlands.RealReductive
