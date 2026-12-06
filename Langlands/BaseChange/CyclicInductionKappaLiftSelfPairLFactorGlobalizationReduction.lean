import Langlands.BaseChange.CyclicInductionDiscreteSeriesPairLFactorReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement
import Langlands.BaseChange.CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement
import Langlands.BaseChange.CyclicInductionKappaLiftContragredientProof
import Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorReduction

/-!
# The self-pair L-factor of a `κ`-lift from cuspidal globalization and temperedness

`CyclicInductionKappaLiftSelfPairLFactorGlobalizationReductionStatement` states that
`CyclicInductionKappaLiftSelfPairLFactorStatement` (Henniart–Herb 1995, 5.1, Theorem (b), with
`τ' = τ̌`) follows from two statements:

* `CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement`: a `κ`-lift of an
  irreducible square-integrable representation is the local component of a cuspidal weak
  induction on a globalization of the cyclic extension (the global input of Henniart–Herb
  8.14);
* `CyclicInductionDiscreteSeriesTemperedStatement` (Henniart–Herb 5.3, Corollary 2): an
  irreducible `κ`-lift of an irreducible square-integrable representation is tempered.

`cyclicInductionKappaLiftSelfPairLFactor_of_globalization` proves it by composing three
theorems of the Library: `cyclicInductionDiscreteSeriesPairLFactor_of_inputs` (the pair identity
of Henniart–Herb 8.1, Theorem (B), from the same two statements),
`cyclicInductionKappaLiftContragredient` (Henniart–Herb 4.5, Proposition (c)) and
`cyclicInductionKappaLiftSelfPairLFactor_of_inputs` (Theorem 5.1(b) from 8.1(B) and 4.5(c)).
This module does not prove either of the two statements.
-/

namespace Langlands.BaseChange

universe u v uV uW

/-- `CyclicInductionKappaLiftSelfPairLFactorStatement` (Henniart–Herb 5.1, Theorem (b), with
`τ' = τ̌`) follows from the cuspidal weak-induction globalization of discrete-series `κ`-lifts
and the temperedness of these lifts (Henniart–Herb 5.3, Corollary 2). -/
def CyclicInductionKappaLiftSelfPairLFactorGlobalizationReductionStatement : Prop :=
  CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement.{u, v, uV, uW} →
    CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW} →
    CyclicInductionKappaLiftSelfPairLFactorStatement.{u, v, uV, uW}

/-- Proof of `CyclicInductionKappaLiftSelfPairLFactorGlobalizationReductionStatement`. The two
statements give the pair identity `CyclicInductionDiscreteSeriesPairLFactorStatement` with both
lifts in the universes `uV`, `uW`; with the contragredient theorem it gives the self-pair
identity. -/
theorem cyclicInductionKappaLiftSelfPairLFactor_of_globalization :
    CyclicInductionKappaLiftSelfPairLFactorGlobalizationReductionStatement.{u, v, uV, uW} :=
  fun hGlob hTemp =>
    cyclicInductionKappaLiftSelfPairLFactor_of_inputs.{u, v, uV, uW}
      (cyclicInductionDiscreteSeriesPairLFactor_of_inputs.{u, v, uV, uW, uV, uW}
        hGlob hGlob hTemp hTemp)
      cyclicInductionKappaLiftContragredient.{u, v, uV, uW}

end Langlands.BaseChange
