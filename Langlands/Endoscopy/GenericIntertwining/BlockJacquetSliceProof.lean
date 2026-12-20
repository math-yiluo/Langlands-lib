import Langlands.Endoscopy.GenericIntertwining.BlockJacquetSliceStatement
import Langlands.Endoscopy.GenericIntertwining.BlockSliceCharts
import Langlands.Endoscopy.GenericIntertwining.BlockTemperedTests

/-! # Proof of the Jacquet slice comparison for adjacent GL blocks -/

noncomputable section

set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining HarmonicAnalysis BlockModels Whittaker MeasureTheory

universe u v

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
attribute [local instance] chartFieldMeasure chartFieldBorel chartCountable chartGLMeasure
  chartGLBorel

/-- The full and pair Jacquet evaluations of adjacent tempered blocks are compatible. -/
theorem jacquetSliceStatement : JacquetSliceStatement.{u,v} := by
  intro p _ F ψ ν N B π hπ i j hij ω hn hω Ω Ω' hΩ hΩ'
  obtain ⟨η, hηn, hη, hα⟩ := ProductWhittakerForm.pair (π := π) hij
    (productWhittakerForm_of_tempered (π := π) (ψ := ψ) hπ hn hω) hn
  refine ⟨η, hηn, hη, fun Γ Γ' hΓ hΓ' => ?_⟩
  have hπ' : ∀ a, (permutedBlocks (Equiv.swap i j) π a).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered
        (permutedBlocks (Equiv.swap i j) π a).representation :=
    fun a => hπ ((Equiv.swap i j)⁻¹ a)
  have ht := testsOnCell_of_tempered.{u,max u v} (π := π) hπ hn hω hΩ
  have ht' := testsOnCell_of_tempered.{u,max u v} (π := permutedBlocks (Equiv.swap i j) π) hπ'
    (permutedDual_ne_zero π (Equiv.swap i j) ω hn)
    (permutedDual_mem π (Equiv.swap i j) ω ψ.complex hω) hΩ'
  let D := B.adjacentMerge i.val (Eq.mp (congrArg (· < B.length) hij.symm) j.isLt)
  have := sFinite_jacquetCell D ν.val.measure
  exact sliceDescent_of_charts.{u,v} hij (pairJacquetChart B hij ψ ν.val.measure)
    (pairJacquetChart_swap B hij ψ ν.val.measure) hΩ hΩ' hΓ hΓ' ht ht' hα

end Langlands.Endoscopy.GenericIntertwining.BlockLine
