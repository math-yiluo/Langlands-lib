import Langlands.Representation.Shahidi.AllRanksSelfDualComparison
import Langlands.Representation.Shahidi.LeviCoefficientUniverseTransport
import Langlands.Representation.Shahidi.LeviUniformComparisonReduction
import Langlands.Representation.RankinSelberg.HighlyRamified.UniverseTransport
import Langlands.Representation.Smooth.Contragredient.Equivalence

/-! # Shahidi's comparison for Levi-stabilized Jacquet integrals -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true
namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg Whittaker

universe uF uV

set_option maxHeartbeats 2400000 in
/-- The uniform local coefficient formula with independent field and
representation universes. Both rectangular measures can be taken self-dual. -/
theorem leviUniformLocalCoefficientGamma :
    LeviUniformLocalCoefficientGammaStatement.{uF, uV} := by
  apply leviUniformLocalCoefficientGamma_iff_rectangular.mpr
  intro p _ F ψ ν hψ m n
  let := F.canonicalTopologicalData.topology
  let := borel F.Carrier
  let := localCoefficientGammaTopologicalRing F.canonicalTopologicalData
  let instGL (d : ℕ) : IsTopologicalGroup (GeneralLinear d F.Carrier) :=
    F.canonicalTopologicalData.generalLinearTopologicalGroup d
  refine ⟨ν.val, ν.val, ?_⟩
  intro V W _ _ _ _ π ρ hπ hρ ω hω
  let e := HighlyRamified.uliftRepresentationEquiv.{uF,uV,uF} π
  let f := HighlyRamified.uliftRepresentationEquiv.{uF,uV,uF} ρ
  have hπ' := (isGeneric_iff_of_equiv ψ m e).mp hπ
  have hρ' := (isGeneric_iff_of_equiv ψ n f).mp hρ
  have hω' := HighlyRamified.hasScalarCharacter_of_equiv f hω
  obtain ⟨C, G, hC, hG, hsign⟩ := selfDualComparisonAgainstAll.{uF,uV} F
    (SmoothRep.of _ hπ'.2.1.1) ψ ν hψ hπ' n (SmoothRep.of _ hρ'.2.1.1) hρ' ω hω'
  obtain ⟨_, h₀⟩ := PadicField.TopologicalData.leviShahidiLocalCoefficientExistence.{uF,uV}
    F.canonicalTopologicalData m n ψ hψ ν.val ν.val ν.val V W π ρ hπ hρ
  refine ⟨C, G, ?_, ?_, hsign⟩
  · exact F.canonicalTopologicalData.isLeviShahidiLocalCoefficient_of_equiv e f
      hπ'.2.1.1 hρ'.2.1.1 hC h₀
  · exact (IsPadicSymmetricGammaFactor.congr_equiv e (smoothContragredientEquiv f).symm).mpr hG

end Langlands.Shahidi
