import Langlands.Endoscopy.TwistedGL.TemperedInductionWhittaker
import Langlands.Representation.RankinSelberg.AnalyticBridge
import Langlands.Representation.RankinSelberg.AnalyticTemperedLFactor
import Langlands.Representation.RankinSelberg.TwoBlockJacquetConvergenceStatement

/-! # The Whittaker line of a normalized product of essentially tempered blocks -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining RankinSelberg Whittaker

universe uF uV

/-- The whole normalized induction has a nonzero spanning Whittaker functional
for arbitrary complex exponents. -/
theorem temperedInductionWhittaker : TemperedInductionWhittakerStatement.{uF,uV} := by
  intro p hp F ψ N hN
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  intro D π s hπ
  let T := F.canonicalTopologicalData
  let := T.topology
  have htype : IsOfWhittakerType r (standardCharacter ψ r)
      (induced T D π s).representation := by
    rcases D with ⟨k, size, pos, total⟩
    obtain ⟨m, rfl⟩ : ∃ m : Fin k → ℕ, size = fun i => m i + 1 :=
      ⟨fun i => size i - 1, funext fun i => (Nat.sub_add_cancel (pos i)).symm⟩
    refine normalizedProductWhittakerType p F ψ r k m total
      (fun i => (twistedBlocks T (succBlockShape m total) π s i).representation) ?_
    intro i
    exact (isOfWhittakerType_twist_iff (standardCharacter ψ (m i)) _ (π i).representation
      (T.isOpen_ker_determinantComplexPower (m i + 1) (s i))
      (determinantComplexPower_upperUnipotent F (m i + 1) (s i))).mpr
        (analyticTemperedWhittakerType F ψ (π i).representation (hπ i).1 (hπ i).2)
  dsimp only
  rw [entrywiseCharacter_eq_standardCharacter ψ r]
  obtain ⟨Ω, hΩ⟩ := htype.exists_ne_zero
  exact ⟨Ω, fun h => hΩ (congrArg Subtype.val h), htype.eq_smul hΩ⟩

end Langlands.Endoscopy.TwistedGL
