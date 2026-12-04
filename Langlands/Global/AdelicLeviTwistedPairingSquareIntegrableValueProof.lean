import Langlands.Global.AdelicLeviSquareIntegrableChartBound
import Langlands.Global.AdelicLeviSquareIntegrablePairing
import Langlands.Global.AdelicLeviTwistedPairingSquareIntegrableConvergenceProof
import Langlands.Global.AdelicLeviTwistedPairingSquareIntegrableValueStatement

/-! # The value of the convergent Levi integral at zero -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported NNReal ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.ArthurTruncation

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces
  ParabolicIwasawaMeasure Langlands.Automorphic.GroupSchemeFunctions

set_option maxHeartbeats 2600000 in
/-- The square-integrable value at zero is the weighted induced inner product.
A common truncation threshold ensures convergence, absolute integrability of
the partly truncated terms and the projection identity. -/
theorem leviTwistedTruncatedInnerProductSquareIntegrableValue :
    LeviTwistedTruncatedInnerProductSquareIntegrableValueStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν D hρ K hKmax hK₀ hKall hKpos N d rho hsmooth hcalc hrho
  classical
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  obtain ⟨c₁, hc₁⟩ := leviTwistedTruncatedInnerProductSquareIntegrableConvergence
    F G T i ν hG hi hν D hρ K hKmax hK₀ hKall hKpos rho hsmooth hcalc hrho
  obtain ⟨c₂, hc₂⟩ := relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay
    relativeTruncationRapidDecay hG hi hν D hρ hKmax hK₀ hKall hKpos rho hsmooth hrho
  obtain ⟨c₃, hc₃⟩ := exists_relativeTruncation_constantTerm_projectionPairing
    hG hi hν D hK₀ hρ hKmax hKall hKpos rho hsmooth hrho
  refine ⟨max c₁ (max c₂ c₃), fun S μM hμM n e β hβc hβs φ ψ hφ hψ Tp hTp => ?_⟩
  let : μM.IsHaarMeasure := hμM
  let SQ := S.1
  let Q := fam.finsetIndex SQ
  have hSQ : SQ ⊆ simpleFinset ν hG hi := Finset.mem_powerset.mp S.2
  have hQ : S.roots = Q.val := (finsetIndex_val_eq hG hi hν hSQ).symm
  have hT₁ α hα := (le_max_left c₁ (max c₂ c₃)).trans_lt (hTp α hα)
  have hT₂ α hα := ((le_max_left c₂ c₃).trans (le_max_right c₁ _)).trans_lt (hTp α hα)
  have hT₃ α hα := ((le_max_right c₂ c₃).trans (le_max_right c₁ _)).trans_lt (hTp α hα)
  let βc : C_c(Fin n → ℝ, ℝ) := ⟨⟨β, hβc⟩, hβs⟩
  let M := Standard.leviScheme i ν S.roots
  let p := Standard.parabolicHom i ν S.roots
  let l := Standard.leviToParabolic i ν S.roots
  let u := Standard.unipotentToParabolic i ν S.roots
  obtain ⟨μQ, hμQHaar, hμQ⟩ : ∃ μQ : Measure (AdelicGroupPoints F M), μQ.IsHaarMeasure ∧
      IsIwasawaCompatibleMeasure K hK₀.isCompact p u l μQ := by
    change ∃ μQ : Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots)),
      μQ.IsHaarMeasure ∧ IsIwasawaCompatibleMeasure K hK₀.isCompact
        (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) μQ
    rw [hQ]
    exact exists_compatibleLeviPairingMeasure hG hi hν hK₀ hKmax SQ
  let : μQ.IsHaarMeasure := hμQHaar
  obtain ⟨W, _, hW, hconv⟩ := hc₁ S μQ hμQHaar n e β hβc hβs φ ψ hφ hψ Tp hT₁
  have formOfIndex (J : Set (characterLattice T)) (hJ : J = Q.val) {f : AdelicGroupPoints F G → ℂ}
      (hf : IsSquareIntegrableInducedForm K hK₀.isCompact rho hsmooth hcalc
        (Standard.parabolicHom i ν J) (Standard.unipotentToParabolic i ν J)
        (Standard.leviToParabolic i ν J) f) :
      IsSquareIntegrableInducedForm K hK₀.isCompact rho hsmooth hcalc
        (fam.p Q) (fam.iU Q) (fam.l Q) f := by
    subst J
    exact hf
  have hφQ := formOfIndex _ hQ hφ
  have hψQ := formOfIndex _ hQ hψ
  have hψm : Measurable ψ := hψQ.1.2.1.1.measurable
  have hmixed (SR : Finset (characterLattice T)) (hSR : SR ∈ SQ.powerset) :
      Integrable (fun z : K × LeftCosetSpace
          (leviParabolicRationalSubgroup i ν (SR : Set (characterLattice T)) S.roots) =>
        leviPairingIntegrandAtZero hG hi D hK₀ hρ SR SQ S.roots Tp e β
          (relativeTruncation hG hi D hK₀ hρ SR Tp φ) ψ z.1 z.2.out)
        ((compactHaarProbability F G K hK₀.isCompact).prod
          (leviParabolicQuotientMeasure i ν (SR : Set (characterLattice T)) S.roots μQ)) := by
    have hRQ := Finset.mem_powerset.mp hSR
    have hle : fam.finsetIndex SR ≤ Q := by
      change (SR : Set (characterLattice T)) ∩ simpleRelativeRoots i ν ⊆
        (SQ : Set (characterLattice T)) ∩ simpleRelativeRoots i ν
      exact inter_subset_inter_left _ (Finset.coe_subset.mpr hRQ)
    have hψP := (rationalParabolic_invariant_of_parabolicQuotient
      hG hi hν hSQ hRQ hψQ.1.1).1
    have hLG (φ' : AdelicGroupPoints F G → ℂ)
        (hφ' : fam.IsAutomorphicOn hsmooth Kinf rho (fam.finsetIndex SR) φ') :=
      hc₂ SR (hRQ.trans hSQ) φ' hφ' Tp hT₂
    have hForm (Ω : Set (AdelicGroupPoints F G)) (hΩ : IsCompact Ω) :=
      hasModerateChartBound_of_squareIntegrable hG hi hν hK₀ hle rho hsmooth hcalc hKmax hψQ Ω hΩ
    by_cases hEq : SR = SQ
    · subst SR
      have hint := integrable_relativeTruncation_mul_of_squareIntegrable_self_at_zero
        hG hi hν D hK₀ hρ rho hsmooth hSQ Tp hLG hφ hψm hψP
        (fun Ω hΩ => hForm Ω hΩ) μQ e hβc hβs
      refine hint.congr (Filter.Eventually.of_forall fun z => ?_)
      simp only [leviPairingIntegrandAtZero, leviPairingKernelOf, LinearMap.zero_apply, Complex.exp_zero,
        mul_one]
      ac_rfl
    · have hint := integrable_relativeTruncation_mul_of_squareIntegrable_at_zero
        hG hi hν D hK₀ hρ rho hsmooth hrho hKmax hSQ hRQ hEq hle Tp hLG hφ hψm hψP
        hForm μQ e hβc hβs
      refine hint.congr (Filter.Eventually.of_forall fun z => ?_)
      simp only [leviPairingIntegrandAtZero, leviPairingKernelOf, LinearMap.zero_apply, Complex.exp_zero,
        mul_one]
      ac_rfl
  have hv := leviTwistedTruncatedInnerProduct_eq_inducedInnerProduct
    hG hi hν D hK₀ hρ hKmax hSQ Tp μQ hμQ e βc rho hsmooth hcalc hφ hψ (hconv 0 hW)
    hmixed (fun SR hSR x => hc₃ (Finset.mem_powerset.mp hSR) hSQ Tp hT₃ hφQ.1 hψQ.1 x)
  let r : ℝ≥0 := Measure.haarScalarFactor μM μQ
  have hμeq : μM = (r : ℝ≥0∞) • μQ := by
    change μM = (Measure.haarScalarFactor μM μQ : ℝ≥0∞) • μQ
    rw [← ENNReal.smul_def]
    exact Measure.isMulLeftInvariant_eq_smul μM μQ
  have hscale (SR : Finset (characterLattice T)) :
      leviParabolicQuotientMeasure i ν (SR : Set (characterLattice T)) (SQ : Set (characterLattice T))
        ((r : ℝ≥0∞) • μQ) =
        (r : ℝ≥0∞) • leviParabolicQuotientMeasure i ν
          (SR : Set (characterLattice T)) (SQ : Set (characterLattice T)) μQ := by
    unfold leviParabolicQuotientMeasure LeftCosetSpace.discreteQuotientMeasure
    exact LeftCosetSpace.quotientMeasure_smul _ μQ _ _
  have hscaleQ :
      LeftCosetSpace.discreteQuotientMeasure
        (rationalSubgroup F (Standard.leviScheme i ν S.roots))
        (isDiscrete_rationalSubgroup F (Standard.leviScheme i ν S.roots)) ((r : ℝ≥0∞) • μQ) =
        (r : ℝ≥0∞) • LeftCosetSpace.discreteQuotientMeasure
          (rationalSubgroup F (Standard.leviScheme i ν S.roots))
          (isDiscrete_rationalSubgroup F (Standard.leviScheme i ν S.roots)) μQ :=
    LeftCosetSpace.quotientMeasure_smul _ μQ _ _
  rw [hμeq]
  calc
    _ = (r : ℝ) • leviTwistedTruncatedInnerProduct hG hi D hK₀ hρ SQ μQ Tp e β
          (halfModulusParameter F _) (halfModulusParameter F _) φ ψ 0 := by
      change leviTwistedTruncatedInnerProduct hG hi D hK₀ hρ SQ ((r : ℝ≥0∞) • μQ) Tp e β
        (halfModulusParameter F _) (halfModulusParameter F _) φ ψ 0 = _
      simp only [leviTwistedTruncatedInnerProduct, hscale, integral_smul_measure,
        ENNReal.coe_toReal, integral_smul, Finset.smul_sum]
    _ = (r : ℝ) • inducedInnerProduct K (hKall S).isCompact p l μQ e β φ ψ :=
      congrArg ((r : ℝ) • ·) hv
    _ = _ := by
      change (r : ℝ) • inducedInnerProduct K (hKall S).isCompact p l μQ e β φ ψ =
        inducedInnerProduct K (hKall S).isCompact p l ((r : ℝ≥0∞) • μQ) e β φ ψ
      simp only [inducedInnerProduct, hscaleQ, integral_smul_measure, ENNReal.coe_toReal, integral_smul]

end Langlands.Global.ArthurTruncation
