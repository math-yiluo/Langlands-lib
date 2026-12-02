import Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeBoundsProof
import Langlands.Global.AdelicNormOneSiegelDominatedIntegrability
import Langlands.Global.AdelicSingleFormRelativeWavePacketTest

/-! # Absolute convergence of wave-packet pairings on the norm-one quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme Automorphic.GroupSchemeFunctions AdelicGroupPoints AdelicSiegelFactors
  Langlands.Analysis.Meromorphic

/-- Siegel decay for wave packets gives absolute convergence of their pairing with a
logarithmically square-integrable automorphic form on the norm-one rational quotient.
The integrand is evaluated at `Quotient.out` and the measure is its quotient Haar measure. -/
def WavePacketNormOnePairingIntegrabilityStatement : Prop :=
  WavePacketSiegelDecayStatement →
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (K : Subgroup (AdelicGroupPoints F G)),
    IsIwasawaCompact (fam.p fam.bot) K →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
    ∀ Θ Φ : AdelicGroupPoints F G → ℂ,
      IsWavePacket F G K rho hsmooth hcalc Θ →
      IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
      Integrable (fun q : NormOneRationalQuotient F G =>
        Θ (q.out : normOneSubgroup F G).val * starRingEnd ℂ (Φ (q.out : normOneSubgroup F G).val))
        (normOneRationalQuotientHaarMeasure F G)

set_option maxHeartbeats 2400000 in
theorem wavePacketNormOnePairingIntegrability : WavePacketNormOnePairingIntegrabilityStatement := by
  intro hDecay F _ _ G _ _ _ fam K hK N d rho hsmooth hcalc hmax hrho Θ Φ hΘ hΦ
  let hG := fam.connectedReductive
  obtain ⟨_, _, hSetup⟩ := exists_siegelAlgebraicSetup_of_generic
    F fam.i fam.ν hG fam.maximalSplit fam.generic
  let P₀ := Standard.parabolicScheme fam.i fam.ν ∅
  let p₀ := Standard.parabolicHom fam.i fam.ν ∅
  have hMin : IsMinimalParabolicSubgroup p₀ := hSetup.2.2.1
  let : IsClosedImmersion p₀.hom.hom.left := hMin.isParabolicSubgroup.isClosedSubgroup
  let : IsAffine P₀.X.left := isAffine_of_isAffineHom p₀.hom.hom.left
  obtain ⟨hΘC, hΘinv, hΘbound⟩ := hDecay F G hG K rho hsmooth hcalc hmax hrho
    ⟨P₀, inferInstance, p₀, inferInstance, hMin, fam.isIwasawaCompact_standardBot hK⟩ Θ hΘ
  obtain ⟨T, i, v, T₀, j, hS, C, t, Ω, e, hΩ, hfin⟩ :=
    normOneSiegelDecayIntegrability F G hG rho hrho
  obtain ⟨m, hm⟩ := logSquareIntegrableSiegelDerivativeBounds F G hG K rho hsmooth hcalc
    hmax hrho fam hK Φ hΦ T i v T₀ j hS C t Ω hΩ
  obtain ⟨L, hL0, hL⟩ := hm []
  obtain ⟨B, hB⟩ := hΘbound T i v T₀ j hS C t Ω hΩ (m + e)
  let b := max B 0
  have hb : 0 ≤ b := le_max_right _ _
  let c := b * L + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (mul_nonneg hb hL0) one_pos
  let I (x : AdelicGroupPoints F G) := Θ x * starRingEnd ℂ (Φ x)
  have hI : Continuous I := hΘC.mul (Complex.continuous_conj.comp hΦ.1.2.1.1)
  have hinv : ∀ r ∈ rationalSubgroup F G, ∀ x, I (r * x) = I x := by
    intro r hr x
    exact congrArg₂ (fun z w : ℂ => z * starRingEnd ℂ w) (hΘinv r hr x) (hΦ.1.1 r hr x)
  let f (x : AdelicGroupPoints F G) := ENNReal.ofReal (‖I x‖ / c)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (hI.norm.div_const c).measurable
  have hfinv : ∀ r ∈ rationalSubgroup F G, ∀ x, f (r * x) = f x := by
    intro r hr x
    simp only [f, hinv r hr x]
  have hdom : ∀ a x, IsSiegelPoint F G T i v T₀ j C t Ω a x → x ∈ normOneSubgroup F G →
      f x ≤ ENNReal.ofReal (siegelModulus F G T i v T₀ j a / adelicLogHeight F G rho x ^ e) := by
    intro a x hx _
    let σ := adelicLogHeight F G rho x
    let δ := siegelModulus F G T i v T₀ j a
    have hσ : 0 < σ := zero_lt_one.trans_le (one_le_adelicLogHeight rho x)
    have hδ : 0 ≤ δ := by
      unfold δ siegelModulus
      exact finprod_nonneg fun _ => finprod_nonneg fun _ => pow_nonneg (NNReal.coe_nonneg _) _
    have hrapid : ‖Θ x‖ ≤ b * Real.sqrt δ / σ ^ (m + e) :=
      (hB a x hx).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (pow_nonneg hσ.le _))
    have hgrow : ‖Φ x‖ ≤ L * Real.sqrt δ * σ ^ m := by
      simpa only [adelicIteratedDirectionalValue_nil] using hL a x hx
    have hPair : ‖I x‖ ≤ b * L * (δ / σ ^ e) := by
      rw [show ‖I x‖ = ‖Θ x‖ * ‖Φ x‖ by simp [I]]
      calc
        _ ≤ (b * Real.sqrt δ / σ ^ (m + e)) * (L * Real.sqrt δ * σ ^ m) :=
          mul_le_mul hrapid hgrow (norm_nonneg _) (by positivity)
        _ = (b * L * (Real.sqrt δ) ^ 2 * σ ^ m) / (σ ^ e * σ ^ m) := by
          rw [pow_add, div_mul_eq_mul_div, mul_comm (σ ^ m) (σ ^ e)]
          congr 1
          ring
        _ = b * L * (δ / σ ^ e) := by
          rw [Real.sq_sqrt hδ, mul_div_mul_right _ _ (pow_ne_zero _ hσ.ne'), mul_div_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hc).mpr
    exact hPair.trans (by
      rw [mul_comm _ c]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (div_nonneg hδ (pow_nonneg hσ.le _)))
  have hIntegral := hfin f hf hfinv hdom
  let H := normOneSubgroup F G
  let Γ := rationalNormOneSubgroup F G
  have hΓ (r : Γ) (x : H) : I (((r : H) * x).val) = I x.val :=
    hinv r.val.val (rationalNormOneSubgroupInclusion F G r).property x.val
  have hEq : (fun q : NormOneRationalQuotient F G => I (q.out : H).val) =
      LeftCosetSpace.lift Γ (fun x : H => I x.val) hΓ := by
    funext q
    have hq : LeftCosetSpace.mk Γ q.out = q := Quotient.out_eq q
    conv_rhs => rw [← hq]
    rfl
  refine ⟨?_, ?_⟩
  · change AEStronglyMeasurable (fun q : NormOneRationalQuotient F G => I (q.out : H).val) _
    rw [hEq]
    exact (LeftCosetSpace.continuous_lift Γ _ hΓ (hI.comp continuous_subtype_val)).aestronglyMeasurable
  · change HasFiniteIntegral (fun q : NormOneRationalQuotient F G => I (q.out : H).val) _
    have he (x : AdelicGroupPoints F G) : ‖I x‖ₑ = ENNReal.ofReal c * f x := by
      change ‖I x‖ₑ = ENNReal.ofReal c * ENNReal.ofReal (‖I x‖ / c)
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne']
    unfold HasFiniteIntegral
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIntegral

section SinglePacket

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

set_option maxHeartbeats 2200000 in
/-- Absolute convergence for the one-form packet integrated in Lebesgue spectral coordinates.
The normalization of `spectralMeasure` is absorbed into the compactly supported coefficient. -/
theorem StandardParabolicFamily.integrable_normOneSingleWavePacketPairing
    (hDecay : WavePacketSiegelDecayStatement) (fam : StandardParabolicFamily F G)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (hmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    (J : StandardIndex F G fam.i fam.ν) (hKJ : IsIwasawaCompact (fam.p J) K)
    (r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J))
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus (fam.A J).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    {φ Φ : AdelicGroupPoints F G → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hKJ.isCompact rho hsmooth hcalc
      (fam.p J) (fam.iU J) (fam.l J) φ)
    (hΦ : IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ)
    (E : ComplexCharacterParameter F (fam.P J) → AdelicGroupPoints F G → ℂ)
    (D : Set (ComplexCharacterParameter F (fam.P J)))
    (hD : Set.range (imaginaryParameter F (fam.P J)) ⊆ D)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hreg : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKJ.eisensteinSeries φ lam)
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (fam.P J))
    {β : (Fin n → ℝ) → ℂ} (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β) :
    let Θ (g : AdelicGroupPoints F G) := ∫ x, β x * E (imaginaryParameter F (fam.P J) (e x)) g
    Integrable (fun y : NormOneRationalQuotient F G =>
      Θ (y.out : normOneSubgroup F G).val * starRingEnd ℂ (Φ (y.out : normOneSubgroup F G).val))
      (normOneRationalQuotientHaarMeasure F G) := by
  intro Θ
  let s : ℝ := (2 * Real.pi) ^ n
  have hs : 0 < s := pow_pos (mul_pos two_pos Real.pi_pos) _
  let coeff (x : Fin n → ℝ) := (s : ℂ) * β x
  have hsingle : fam.IsSingleFormWavePacket K rho hsmooth hcalc Θ := by
    refine ⟨J, inferInstance, hKJ, r, inferInstance, inferInstance, inferInstance, hA, hT,
      φ, n, e, coeff, E, D, hφ, contDiff_const.mul hβ, hβc.mul_left, hD, hE, hreg, ?_⟩
    funext g
    symm
    rw [spectralMeasure, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), inv_pow, Complex.real_smul]
    change (↑s⁻¹ : ℂ) * (∫ x, (↑s * β x) * E (imaginaryParameter F (fam.P J) (e x)) g) = _
    simp_rw [mul_assoc, integral_const_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_mul]
  exact wavePacketNormOnePairingIntegrability hDecay F G fam K hK rho hsmooth hcalc hmax hrho
    Θ Φ hsingle.isWavePacket hΦ

end SinglePacket

end Langlands.Global
