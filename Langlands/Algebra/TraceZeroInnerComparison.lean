import Langlands.Algebra.TraceZeroInnerComparisonStatement
import Langlands.Algebra.TraceZeroInvariantForm
import Langlands.Algebra.TraceTransferBaseChange

/-! # A common transfer functional for split and division factors -/

noncomputable section
open scoped TensorProduct
open Module
universe u
namespace Langlands.CentralSimple

/-- The transferred trace and reduced trace formulas use the same functional
when the pairings agree over a splitting extension fixing the center. -/
theorem traceZeroInnerComparison : TraceZeroInnerComparisonStatement.{u} := by
  intro K E V D L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd e hc S T B q hB hs hi hq
  obtain ⟨l, hl, h⟩ := traceZeroInvariantForm (E := E) (V := V) B hB hs hi
  refine ⟨l, hl, h, fun x => ?_⟩
  obtain ⟨z, hz, he⟩ := hq x
  apply (algebraMap K L).injective
  let i := S.subtype.restrictScalars K
  let f := l.comp ((LinearMap.trace E V).restrictScalars K)
  have hb : ∀ s t, B s t = f (i s * i t) := h
  have ht := TraceTransfer.extend_pairing B i f hb z z
  change i.baseChange L z = _ at hz
  rw [he, ht, hz, ← map_mul e, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_two]
  exact TraceTransfer.extend_trace hd e hc l _

end Langlands.CentralSimple
