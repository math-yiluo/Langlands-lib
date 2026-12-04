import Langlands.Global.AdelicEisensteinTruncationReduction
import Langlands.Global.AdelicEisensteinSlicedWeakRemainderOrthogonality
import Langlands.Global.AdelicEisensteinCharacteristicShellBounds
import Langlands.Global.AdelicMinimalWeakShellRemainder
import Langlands.Global.AdelicEisensteinPacketPairingVanishing
import Langlands.Global.AdelicProperEisensteinNormOneOrthogonalityProof
import Langlands.Global.AdelicEisensteinTruncationImaginaryInputs

/-! # The four source estimates from weak Bruhat continuation and packet decay -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open StandardParabolicFamily GroupScheme AdelicGroupPoints ImaginaryAxis
  Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The weak Bruhat formula, imaginary continuation and Siegel decay of wave packets
imply the four analytic source inputs to the truncation induction. -/
def EisensteinTruncationSourceAssemblyStatement : Prop :=
  EisensteinWeakBruhatConstantTermStatement → EisensteinImaginaryContinuationStatement →
  WavePacketSiegelDecayStatement → EisensteinTruncationSourceHypothesesStatement

set_option maxHeartbeats 5700000 in
set_option synthInstance.maxHeartbeats 650000 in
theorem eisensteinTruncationSourceAssembly : EisensteinTruncationSourceAssemblyStatement := by
  intro hWB hCont hDecay F _ _ G _ _ _ fam hRoots K hK C T₀ vol hMax hMaxM hPos hC hCov _ hVol
    P hP N d rho hsmooth hcalc hrho Φ φ hΦ hφ hKP r hi hW hF hA hT E DE hDE hE hReg n m e ec eT hec
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst N
      exact absurd (fam.standardIndex_eq_top_of_rank_zero rho hrho P) hP
    · exact h0
  let E₀ (x : Fin n → ℝ) := E (imaginaryParameter F (fam.P P) (e x))
  have hEq (x : Fin n → ℝ) : E (ec (imaginarySlice x)) = E₀ x := congrArg E (hec x)
  have hRat (x : Fin n → ℝ) : IsLeftInvariantUnder F G (rationalSubgroup F G) (E₀ x) :=
    eisensteinContinuation_leftRationalInvariant hKP hφ.1.1 (fam.isUnipotentRadical P) r hA hT
      fam.connectedReductive hE hReg (hDE (mem_range_self (e x)))
  obtain ⟨Rg, hPoint⟩ := fam.eisensteinCharacteristicShellBounds hK C T₀ rho hsmooth hcalc
    hWB hCont hRoots hC hCov hMax hMaxM hrho P hP Φ φ hΦ hφ hKP r hA hT E DE hDE hE hReg e eT
  refine ⟨?_, ⟨Rg, ?_⟩, ?_, ?_⟩
  · intro hKM J _ _ x I hI χ s v hχ hDec y k
    rw [hEq x] at hχ
    exact fam.eisensteinSlicedWeakRemainderOrthogonality hK rho hsmooth hcalc hWB hCont
      properEisensteinNormOneOrthogonality hN hrho hMax hMaxM hPos P φ hφ hKP r hA hT E DE hDE hE hReg
      hKM J (e x) I hI χ s v hχ hDec y k
  · intro δ hδ B₀ hB₀ J hJ _
    simpa only [hec] using hPoint δ hδ B₀ hB₀ J hJ
  · intro data hData
    have hBot : fam.bot ≠ fam.top := fun h => hRoots.ne_empty (congrArg Subtype.val h).symm
    have hExact (x : Fin n → ℝ) :=
      fam.minimalWeakTermTwistSum hK rho hsmooth hcalc hWB hMax hMaxM hrho P φ hφ hKP r hA hT E DE
        hDE hE hReg (e x)
    have hData' (x : Fin n → ℝ) : fam.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hK 1
        (E₀ x) Φ (data x) := by
      rw [← hEq x]
      exact hData x
    obtain ⟨Rm, hRm⟩ := fam.minimalWeakShellRemainder hK C T₀ rho hsmooth hcalc hCov (hMaxM fam.bot)
      vol hVol eT E₀ Φ hRat hΦ.1.1 data hData' hExact Rg (fun δ hδ B₀ hB₀ => hPoint δ hδ B₀ hB₀ _ hBot)
    exact ⟨Rm, fun δ hδ B₀ hB₀ => by simpa only [hec] using hRm δ hδ B₀ hB₀⟩
  · simpa only [hec] using eisensteinPacketPairingVanishing hDecay fam hK rho hsmooth hcalc hMax hrho
      P hP hKP r hA hT φ Φ hφ hΦ E DE hDE hE hReg e

/-- The characteristic-to-regularized estimate follows from the continued weak
Bruhat formula, imaginary continuation and Siegel decay of the Eisenstein packets. -/
def EisensteinTemperedTruncationEstimateFromAnalyticInputsStatement : Prop :=
  EisensteinWeakBruhatConstantTermStatement → EisensteinImaginaryContinuationStatement →
  WavePacketSiegelDecayStatement → EisensteinTemperedTruncationEstimateStatement

theorem eisensteinTemperedTruncationEstimateFromAnalyticInputs :
    EisensteinTemperedTruncationEstimateFromAnalyticInputsStatement := by
  intro hWB hCont hDecay
  exact eisensteinTemperedTruncationEstimateReduction hWB hCont properEisensteinNormOneOrthogonality
    (eisensteinTruncationSourceAssembly hWB hCont hDecay)

/-- The local inner product formula for smooth Eisenstein packets implies the
characteristic-to-regularized truncation estimate. -/
def EisensteinTemperedTruncationEstimateFromLocalPacketPairingStatement : Prop :=
  LocalWavePacketInnerProductStatement → EisensteinTemperedTruncationEstimateStatement

theorem eisensteinTemperedTruncationEstimateFromLocalPacketPairing :
    EisensteinTemperedTruncationEstimateFromLocalPacketPairingStatement := by
  intro hPair
  obtain ⟨hWB, hCont, hDecay⟩ := eisensteinTruncationImaginaryInputs hPair
  exact eisensteinTemperedTruncationEstimateFromAnalyticInputs hWB hCont hDecay

/-- The uniform pairing asymptotics (asserted where every coroot denominator of the finite main
term is nonzero), joint measurability and locally uniform fibrewise `L²` estimates of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` imply the characteristic-to-regularized
estimate through the local packet formula. -/
theorem eisensteinTemperedTruncationEstimate_of_uniformAsymptotics
    (hAsym : LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement) :
    EisensteinTemperedTruncationEstimateStatement := by
  obtain ⟨hWB, hCont, hDecay⟩ := eisensteinTruncationImaginaryInputs_of_uniformAsymptotics hAsym
  exact eisensteinTemperedTruncationEstimateFromAnalyticInputs hWB hCont hDecay

end Langlands.Global
