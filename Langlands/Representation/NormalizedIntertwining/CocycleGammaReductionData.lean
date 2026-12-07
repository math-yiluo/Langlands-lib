import Langlands.Representation.NormalizedIntertwining.CocycleGammaSquareIntegrable
import Langlands.Representation.Classification.SupercuspidalInductionTransports
import Langlands.Representation.RankinSelberg.TwoBlockUniverseTransport

/-! # Standard modules of square-integrable Langlands data as blocks -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear HarmonicAnalysis RankinSelberg PadicField.TopologicalData

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance gammaReductionTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

/-- The standard modules of a family of Langlands data, as blocks of the same shape. -/
def standardBlocks {N : ℕ} {B : BlockShape N}
    (d : ∀ i, SquareIntegrableLanglandsDatum.{uV, uF} F.canonicalTopologicalData (B.size i)) :
    Blocks.{uF, max uF uV} F.canonicalTopologicalData B :=
  fun i => (d i).induced

/-- If every block is the Langlands quotient of its datum, the standard modules map
onto the blocks by a family of surjective intertwiners. -/
theorem exists_surjective_standardBlocks {N : ℕ} {B : BlockShape N}
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (d : ∀ i, SquareIntegrableLanglandsDatum.{uV, uF} F.canonicalTopologicalData (B.size i))
    (hd : ∀ i, (d i).IsLanglandsQuotient (π i)) :
    ∃ f : ∀ i, (standardBlocks F d i).representation.IntertwiningMap (π i).representation,
      ∀ i, Function.Surjective (f i) := by
  choose f hf using fun i => (hd i).2
  exact ⟨f, hf⟩

/-- Each standard block is the twisted normalized product of its datum with zero
exponents: the form of the inner blocks used for refinement. -/
def standardBlocksRefinementIso {N : ℕ} {B : BlockShape N}
    (d : ∀ i, SquareIntegrableLanglandsDatum.{uV, uF} F.canonicalTopologicalData (B.size i))
    (i : Fin B.length) :
    standardBlocks F d i ≅
      F.canonicalTopologicalData.twistedProductInduced (d i).shape (d i).blocks 0 :=
  (F.canonicalTopologicalData.twistedProductInducedZeroIso (d i).shape (d i).blocks 0
    fun _ => rfl).symm

end Langlands.NormalizedIntertwining
