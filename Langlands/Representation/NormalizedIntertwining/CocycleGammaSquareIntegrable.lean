import Langlands.Representation.NormalizedIntertwining.CocycleGammaComposition
import Langlands.Representation.Classification.Tempered

/-! # Reduction of the two-block gamma composition to square-integrable blocks -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis RankinSelberg

universe uF uV

/-- Gamma composition for the standard ordered pair of irreducible admissible blocks
that are essentially square-integrable. -/
def SquareIntegrableTwoBlockGammaCompositionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks m n hm hn)),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsEssentiallySquareIntegrable (π i).representation) →
    GammaCompositionFor.{uF, uV} (B := Shahidi.twoBlocks m n hm hn) F ψ ν π
      (0 : Fin 2) (1 : Fin 2)

/-- The two-block gamma composition for irreducible admissible blocks follows from
its case of essentially square-integrable blocks. -/
def TwoBlockGammaCompositionReductionStatement : Prop :=
  SquareIntegrableTwoBlockGammaCompositionStatement.{uF, uV} →
    TwoBlockGammaCompositionStatement.{uF, uV}

end Langlands.NormalizedIntertwining
