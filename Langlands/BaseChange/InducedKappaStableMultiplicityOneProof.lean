import Langlands.BaseChange.InducedKappaStableMultiplicityOneReduction
import Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearHighestDerivativeIrreducibilityProof

/-!
# A `κ`-stable constituent of multiplicity one

The highest-derivative reduction and the all-field irreducibility theorem give
`InducedKappaStableMultiplicityOneStatement`. See the paired Markdown.
-/

set_option autoImplicit false

namespace Langlands.BaseChange

universe u uV

/-- The normalized product of `κ`-stable irreducible admissible representations
has a `κ`-stable irreducible constituent of multiplicity one whenever the product
has finite length. -/
theorem inducedKappaStableMultiplicityOne : InducedKappaStableMultiplicityOneStatement.{u, uV} :=
  inducedKappaStableMultiplicityOneFromHighestDerivativeIrreducibility.{u, uV}
    (fun F T => AllFieldBZ.Derivative.generalLinearHighestDerivativeIrreducibility.{u, uV} F T)

end Langlands.BaseChange
