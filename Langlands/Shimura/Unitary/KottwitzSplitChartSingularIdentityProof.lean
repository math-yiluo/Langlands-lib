import Langlands.Shimura.Unitary.KottwitzSplitChartSelfDualAssembly
import Langlands.Shimura.Unitary.KottwitzSplitChartFactorSingularIdentity
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPi
import Langlands.Shimura.Unitary.KottwitzSplitCentralizerLengthProof

/-!
# The singular orbital identity at the split charts

This module proves `SplitChartSingularOrbitalIdentityStatement`, the signed comparison of
orbital and twisted orbital integrals at singular semisimple norms of the split unramified
charts (Arthur–Clozel, Chapter 1, Lemmas 3.6 and 3.7). It applies
`splitChartSingularOrbitalIdentity_of_factor` to the singular identity on one upper factor
(`upperFactorSingularIdentity`), the volume comparisons of self-dual measures (`selfDualPi`) and
the split-rank formulas for the centralizers (`splitChartCentralizerLength`).
-/

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

/-- **Arthur–Clozel's signed orbital identity at singular semisimple norms of the split
unramified charts.** -/
theorem splitChartSingularOrbitalIdentity :
    SplitChartSingularOrbitalIdentityStatement.{u, v, w, uU} :=
  splitChartSingularOrbitalIdentity_of_factor upperFactorSingularIdentity.{u, v, w, uU}
    Langlands.HarmonicAnalysis.UnitConjugation.selfDualPi.{0, v, v, 0}
    Langlands.HarmonicAnalysis.UnitConjugation.selfDualPi.{0, v, max v uU, uU}
    splitChartCentralizerLength.{u, v, w, uU}

end Langlands.Shimura.KottwitzLocal
