import Langlands.GroupScheme.KottwitzKillingCoversReduction
import Langlands.GroupScheme.KottwitzKillingCovers
import Langlands.GroupScheme.KottwitzSignHilbertReduction
import Langlands.GroupScheme.KottwitzRankSignLocalReduction
import Langlands.GroupScheme.KottwitzRankSignNormReduction
import Langlands.GroupScheme.KottwitzTraceReduction
import Langlands.GroupScheme.KottwitzKillingDecompositionReduction

/-! # The product formula for Kottwitz signs -/

universe u
namespace Langlands.GroupScheme

/-- The comparison on simply connected covers gives the trace decomposition
of the full local Killing forms with the required rank parity. -/
theorem kottwitzKillingDecomposition : KottwitzKillingDecompositionStatement.{u} :=
  kottwitzKillingCoversReduction kottwitzKillingCovers

/-- The finite-place Kottwitz signs have finite support and their product
times the product of the real-place signs is one. -/
theorem kottwitzSignProductFormula : KottwitzSignProductFormulaStatement.{u} :=
  kottwitzSignHilbertReduction (kottwitzRankSignLocalReduction
    (kottwitzRankSignNormReduction (kottwitzTraceReduction
      (kottwitzKillingDecompositionReduction kottwitzKillingDecomposition))))

end Langlands.GroupScheme
