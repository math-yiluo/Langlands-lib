import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactPairReductionStatement
import Langlands.Representation.RealReductive.Bridge.ClozelTraceScalingProof
import Langlands.Representation.RealReductive.Bridge.ClozelMatrixTestProof
import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactRegularityProof
import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactMeasuresProof
import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactPairProof
import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactRepresentationProof
import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactCoefficientProof
import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactCohomologyProof

/-! # The real-place pair at signature `(n−1,1)` -/

namespace Langlands.RealReductive.Bridge

open MeasureTheory Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open scoped Langlands.RealReductive

set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] complexGroup_borelSpace
attribute [local instance high] ClozelRealPlace.quotientMeasurableSpace
attribute [local instance] ClozelRealPlace.quotient_borelSpace

private theorem clozelNoncompactScale {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℂ) ^ ((n - 1) * (n - (n - 1))) / (n.choose (n - 1) : ℂ) =
      (-1 : ℂ) ^ (n - 1) / n ∧ (-1 : ℂ) ^ (n - 1) / n ≠ 0 := by
  rcases hn.eq_or_lt with h | h
  · subst n
    norm_num
  · rw [Nat.choose_symm h.le, Nat.choose_one_right, show n - (n - 1) = 1 by omega, mul_one]
    exact ⟨rfl, div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (by omega))⟩

set_option maxHeartbeats 1000000 in
/-- Use the shared complex test with the normalized Euler–Poincaré function
for the prescribed coefficient and the prescribed Haar measures. -/
theorem clozelNoncompactPairReduction : ClozelNoncompactPairReductionStatement := by
  intro n hC hE hn κ hκ W _ _ ξK ξ hfd hirr hwt hξ μG μU hG hU
  let R := clozelNoncompactUnitary n
  let e := clozelNoncompactUnitaryZeroGroupEquiv n
  have hd : IsUnitaryDifferential (noncompactInvolution n) ξK ξ := by
    intro γ X hγ w ℓ
    exact hξ γ (HarrisUnitaryLieAlgebra.mk X) ⟨hγ.1, fun _ => hγ.2⟩ w ℓ
  obtain ⟨φ, hφ, hφK, htw, hass⟩ := hC hn (n - 1) (Nat.sub_le n 1) (Or.inr rfl)
    (noncompactInvolution n) (fun _ => rfl) κ hκ W ξK ξ hfd hirr hwt hd μG hG
  obtain ⟨eK, eL, hk, hl, hK, hAd⟩ := clozelNoncompactPair n
  obtain ⟨ht, hrep⟩ := clozelNoncompactRepresentation n
  obtain ⟨F, _, ρF, dF, f, hdim, hF, _, htr, _, hfK, hfL⟩ :=
    clozelNoncompactCoefficient n ht eK eL hk hl W ξK ξ hξ
  obtain ⟨hμ, htrace, horb⟩ := clozelNoncompactMeasures n μU hU
  obtain ⟨g, hg, hgs, _, hgK, hT, hne, hel⟩ := hE
    (clozelNoncompactUnitaryConnectedRealPoints n) (connectedSpace_clozelNoncompactUnitary hn)
    (clozelNoncompactUnitary_zeroGroup n) F hdim ρF dF hF (μU.map e) hμ Set.univ Filter.univ_mem
  let a := (-1 : ℂ) ^ (n - 1) / n
  obtain ⟨ha, ha0⟩ := clozelNoncompactScale hn
  obtain ⟨htest, hbi⟩ := clozelMatrixTest n _ R g hg hgs hgK a
  rw [clozelNoncompactUnitary_maximalCompact] at hbi
  refine ⟨φ, fun u => a * g u, hφ, hφK, htest, hbi, htw, ⟨a, ha0, ?_⟩, ?_⟩
  · intro P
    obtain ⟨hadm, ρ, π, hP, v, hlen, _, hvK, hvL⟩ := hrep eK eL hk hl P
    have heuler := (clozelNoncompactCohomology n hn eK eL hK hAd P W ξK ξ ρ π ρF dF v f
      hvK hvL hfK hfL).2
    have htP := (htrace P g _).mp (hT (clozelNoncompactHilbert P) hadm ρ π hP hlen)
    rw [← heuler] at htP
    simpa only [one_smul, mul_one] using clozelTraceScaling P.action μU g 1 _ a 1 htP
  · have hc : Continuous g := by
      let := moduleNormedRing (MatrixAlgebra n)
      let := moduleNormedAlgebra (MatrixAlgebra n)
      let := R.expChartedSpace
      exact hg.continuous
    have h := hass μU hU g hc hgs
    rw [ha] at h
    apply h
    · intro γ hr hnell c O
      obtain ⟨hreg, he⟩ := clozelNoncompactRegularity n hn γ hr
      obtain ⟨m, _, hm⟩ := horb γ c O
      rw [← hm g]
      exact hne (e γ) hreg (mt he.mp hnell) m
    · intro γ hr hell c O
      obtain ⟨_, he⟩ := clozelNoncompactRegularity n hn γ hr
      obtain ⟨m, hmass, hm⟩ := horb γ c O
      rw [← hm g, ← hmass, ← htr γ]
      exact hel (e γ) (he.mpr hell) m

end Langlands.RealReductive.Bridge
