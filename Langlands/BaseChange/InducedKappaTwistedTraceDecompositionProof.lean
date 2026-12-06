import Langlands.BaseChange.InducedKappaTwistedTraceDecompositionReduction
import Langlands.BaseChange.InducedKappaStableMultiplicityOneProof

/-!
# The induced `κ`-twisted trace decomposition

The reduction from a `κ`-stable constituent of multiplicity one and the proof of that
multiplicity-one statement give `InducedKappaTwistedTraceDecompositionStatement`. See the
paired Markdown.
-/

set_option autoImplicit false

namespace Langlands.BaseChange

universe u uV

/-- The `κ`-twisted trace of the normalized product induction of `κ`-stable irreducible
admissible representations, with its induced operator, is a finite combination of `κ`-twisted
traces of pairwise inequivalent irreducible admissible representations with coefficients not
all zero, for every Haar measure. -/
theorem inducedKappaTwistedTraceDecomposition :
    InducedKappaTwistedTraceDecompositionStatement.{u, uV} :=
  inducedKappaTwistedTraceDecompositionFromMultiplicityOne.{u, uV}
    inducedKappaStableMultiplicityOne.{u, uV}

end Langlands.BaseChange
