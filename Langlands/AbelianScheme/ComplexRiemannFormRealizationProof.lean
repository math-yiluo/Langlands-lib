import Langlands.AbelianScheme.ComplexAppellHumbertPositiveMultipleProof
import Langlands.AbelianScheme.ComplexAppellHumbertWeil
import Langlands.AbelianScheme.ComplexRiemannFormRealizationReduction

/-! # Realization of positive Riemann forms on complex periods -/

namespace Langlands.AbelianScheme

/-- Every positive Riemann form on the periods of a complex abelian scheme
computes the finite Weil values of the Mumford map of an ample line bundle,
with one of the two signs in `IsComplexWeilForm`. -/
theorem complexRiemannFormRealization : ComplexRiemannFormRealizationStatement :=
  complexRiemannFormRealization_of_appellHumbert
    complexAppellHumbertWeil complexAppellHumbertPositiveMultiple

end Langlands.AbelianScheme
