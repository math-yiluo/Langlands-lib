import Langlands.Shimura.Unitary.KottwitzSplitChartSingularParts
import Langlands.Shimura.Unitary.KottwitzSplitChartSemisimpleStableClassProof
import Langlands.Shimura.Unitary.KottwitzSplitChartSemisimpleNormFibre
import Langlands.Shimura.Unitary.KottwitzSplitChartSemisimpleIntegrability
import Langlands.Shimura.Unitary.KottwitzSplitChartSingularIdentityProof
import Langlands.Shimura.Unitary.KottwitzSplitChartSingularVanishing

/-!
# Kottwitz's matching at all elements of the split charts from the regular semisimple elements

This module proves `SplitChartSingularPassageStatement`: at the split unramified charts, the
signed stable orbital matching `StableOrbitalMatchingAt B gamma` at every regular semisimple
element implies it at every element (Kottwitz, Invent. Math. 108 (1992), §5, deducing the
identity at singular semisimple elements from Arthur–Clozel, Chapter 1). The proof applies
`splitChartSingularPassage_of_parts` to the proofs of its five component statements.
-/

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

/-- **Kottwitz's stable orbital matching at all elements of the split unramified charts from
the regular semisimple elements.** -/
theorem splitChartSingularPassage : SplitChartSingularPassageStatement.{u, v, w, uU} :=
  splitChartSingularPassage_of_parts splitChartSemisimpleStableClass
    splitChartSemisimpleNormFibre splitChartSemisimpleIntegrability
    splitChartSingularOrbitalIdentity splitChartSingularOrbitalVanishing

end Langlands.Shimura.KottwitzLocal
