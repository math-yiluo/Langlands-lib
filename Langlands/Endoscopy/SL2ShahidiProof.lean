import Langlands.Endoscopy.SL2Shahidi
import Langlands.Endoscopy.SL2Unramified
import Langlands.Endoscopy.TateScale
import Langlands.LocalFactor.RankOneStabilityCoset
import Langlands.Endoscopy.SL2ContinuationProof
import Langlands.Endoscopy.SL2CoefficientProof

/-! # The opposite pinning on split SL₂

`shahidiStatement_of` derives `ShahidiStatement` from `ContinuationStatement` and
`CoefficientStatement`; `shahidiStatement` combines it with the theorems
`continuation` and `coefficient`. -/

noncomputable section

open MeasureTheory Filter Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open Langlands.Endoscopy.TateRecovery Langlands.GroupScheme.SplitExistence
open scoped Topology

namespace Langlands.Endoscopy.SL2

universe u

/-- A homomorphism to positive real units is trivial on `-1`. -/
theorem nnrealUnits_neg_one {K : Type u} [Field K] (φ : Kˣ →* NNRealˣ) : φ (-1) = 1 := by
  have h : φ (-1) ^ 2 = 1 := by
    rw [← map_pow]
    simp
  apply Units.ext
  have h' : ((φ (-1) : NNReal)) ^ 2 = 1 ^ 2 := by
    have := congrArg Units.val h
    simpa using this
  simpa using (pow_left_inj₀ zero_le zero_le_one two_ne_zero).mp h'

theorem sl2Upper_zero {K : Type u} [Field K] : sl2Upper (0 : K) = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sl2Upper]

/-- The value of a character at `-1` squares to one. -/
theorem quasicharacter_neg_one_mul_self {K : Type u} [Field K] [TopologicalSpace K]
    (χ : Quasicharacter K) : (χ (-1) : ℂ) * χ (-1) = 1 := by
  rw [← Units.val_mul, ← map_mul, neg_one_mul, neg_neg, map_one, Units.val_one]

section Local

variable {K : Type u} [Field K] [TopologicalSpace K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K]

/-- A section of the normalized principal series transforms by `χ(-1)` under the
diagonal element `m(-1)`; both moduli are trivial at `-1`. -/
theorem IsSection.neg_one_mul {χ : Quasicharacter K} {s : ℂ} {f : G K → ℂ}
    (hf : IsSection χ s f) (g : G K) : f (sl2Diag (-1) * g) = (χ (-1) : ℂ) * f g := by
  obtain ⟨v, rfl⟩ := hf
  have h := v.1.2 (upper (-1) 0) g
  have hu : ((B K).subtype (upper (-1) 0) : G K) = sl2Diag (-1) := by
    change (sl2Diag (-1 : Kˣ) * sl2Upper (0 : K) : G K) = sl2Diag (-1)
    rw [sl2Upper_zero, mul_one]
  rw [hu] at h
  change v.1.1 (sl2Diag (-1) * g) = _ at h
  simp only [sectionValue]
  rw [h]
  change ((Jacquet.complexCharacter (Plancherel.fieldNormUnits K)
      (first K (upper (-1) 0)) : ℂˣ) : ℂ) •
    (((χ.toMonoidHom * Shahidi.complexPower (Plancherel.fieldNormUnits K) s)
      (first K (upper (-1) 0)) : ℂˣ) : ℂ) • v.1.1 g = _
  rw [first_upper]
  simp [Jacquet.complexCharacter, Shahidi.complexPower, nnrealUnits_neg_one]

theorem absPower_neg_one (z : ℂ) : absPower (-1 : Kˣ) z = 1 := by
  simp [absPower]

/-- With Shahidi's representative the integrand is the translate by `m(-1)`. -/
theorem shahidiJ_eq [MeasurableSpace K] (μ : AdditiveHaarMeasure K) {χ : Quasicharacter K}
    {s : ℂ} {f : G K → ℂ} (hf : IsSection χ s f) :
    shahidiJ μ f = (χ (-1) : ℂ) • intertwine μ f := by
  funext g
  simp only [shahidiJ, intertwine, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [shahidi_chart, mul_assoc, hf.neg_one_mul]

end Local

/-- The compact Jacquet functional is homogeneous, directly from its formula. -/
theorem stableOmega_smul {K : Type u} [Field K] [TopologicalSpace K] [MeasurableSpace K]
    (ψ : UnitaryAdditiveCharacter K) (μ : AdditiveHaarMeasure K)
    (c : ℂ) (f : G K → ℂ) : stableOmega ψ μ (c • f) = c * stableOmega ψ μ f := by
  simp only [stableOmega, omega, difference, Pi.smul_apply, smul_eq_mul]
  rw [← mul_div_assoc]
  congr 1
  simp_rw [← mul_sub, mul_assoc]
  exact integral_const_mul c _

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)

theorem scaledHaar_neg_one
    (μ : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology)) :
    scaledHaar T μ (-1) = μ := by
  let := T.topology
  let := borel F.Carrier
  apply AdditiveHaarMeasure.ext
  rw [scaledHaar_measure, nnrealUnits_neg_one, Units.val_one, NNReal.sqrt_one, one_smul]

theorem splitLambda_eq_one
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (μ : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology)) :
    splitLambda T ψ μ = 1 :=
  div_self (epsilon_ne_zero T 1 ψ μ (1 / 2))

/-- The comparison for the opposite pinning follows from agreement of the
continued intertwiner with the integral and from the full rank-one local
coefficient. -/
theorem shahidiStatement_of (hJ : ContinuationStatement F T) (hC : CoefficientStatement F T) :
    ShahidiStatement F T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  intro χ ψ μ hχ hμ
  dsimp only
  have hsq := quasicharacter_neg_one_mul_self χ
  have hlam : ∀ ψ₀ : UnitaryAdditiveCharacter F.Carrier, splitLambda T ψ₀ μ = 1 :=
    fun ψ₀ => splitLambda_eq_one T ψ₀ μ
  have hγ : ∀ s, tateGamma T χ (ψ.scale (-1)) μ s = (χ (-1) : ℂ) * tateGamma T χ ψ μ s := by
    intro s
    have h := tateGamma_scale T χ ψ μ (-1) s
    rwa [scaledHaar_neg_one, absPower_neg_one, mul_one] at h
  have hS : ∀ s, (splitLambda T (ψ.scale (-1)) μ)⁻¹ * tateGamma T χ (ψ.scale (-1)) μ s =
      (χ (-1) : ℂ) * tateGamma T χ ψ μ s := by
    intro s
    rw [hlam, inv_one, one_mul, hγ]
  obtain ⟨hstrip, -, -, ⟨hmero, hfam⟩, huniq⟩ := hC χ ψ μ hχ hμ
  refine ⟨?_, ?_, hlam ψ, hlam _, ?_, hS, ?_, ?_, ?_, ?_⟩
  · intro t
    simp
  · have h := scaledHaar_isSelfDual T ψ μ (-1) hμ
    rwa [scaledHaar_neg_one] at h
  · rw [hlam, hlam]
  · intro s hs f hf
    have hJf := shahidiJ_eq μ hf
    refine ⟨hJf, ?_, ?_⟩
    · rw [hJf, (((hJ χ μ hχ).1 s f hf).2 hs).2.2]
    · intro hs1
      rw [hS, hJf, stableOmega_smul,
        ← ((hstrip s hs hs1).2.1 f hf).2.2]
      calc (χ (-1) : ℂ) * tateGamma T χ ψ μ s *
            ((χ (-1) : ℂ) * stableOmega ψ μ (intertwine μ f)) =
          ((χ (-1) : ℂ) * χ (-1)) * (tateGamma T χ ψ μ s * stableOmega ψ μ (intertwine μ f)) := by
            ring
        _ = _ := by rw [hsq, one_mul]
  · have h : (fun s => (splitLambda T (ψ.scale (-1)) μ)⁻¹ * tateGamma T χ (ψ.scale (-1)) μ s) =
        fun s => (χ (-1) : ℂ) * tateGamma T χ ψ μ s := funext hS
    rw [h]
    exact (MeromorphicOn.const _).mul hmero
  · intro f hf z
    filter_upwards [hfam f hf z] with s hs
    rw [hS, stableOmega_smul, ← hs]
    calc (χ (-1) : ℂ) * tateGamma T χ ψ μ s *
          ((χ (-1) : ℂ) * stableOmega ψ μ (continuedJ T χ μ s (f s))) =
        ((χ (-1) : ℂ) * χ (-1)) *
          (tateGamma T χ ψ μ s * stableOmega ψ μ (continuedJ T χ μ s (f s))) := by ring
      _ = _ := by rw [hsq, one_mul]
  · intro C hCm hCf z
    have hC' : IsLocalCoefficient T χ ψ μ (fun s => (χ (-1) : ℂ) * C s) := by
      refine ⟨(MeromorphicOn.const _).mul hCm, fun f hf w => ?_⟩
      filter_upwards [hCf f hf w] with s hs
      rw [stableOmega_smul] at hs
      rw [← hs]
      ring
    filter_upwards [huniq _ hC' z] with s hs
    rw [hS, ← hs, ← mul_assoc, hsq, one_mul]

end Padic

/-- For the opposite pinning of split SL₂, both corrected products equal
`χ(-1) γ(s, χ, ψ)`, the local coefficient of the changed intertwining operator
(AGIKMS, §2.6 with Proposition 2.7.3). -/
theorem shahidiStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : ShahidiStatement F T :=
  shahidiStatement_of T (continuation F T) (coefficient F T)

end Langlands.Endoscopy.SL2
