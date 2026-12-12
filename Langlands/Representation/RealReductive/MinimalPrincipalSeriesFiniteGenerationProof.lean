import Langlands.Representation.RealReductive.MinimalPrincipalSeriesFiniteGenerationReductionProof
import Langlands.Representation.RealReductive.NormalizedInductionAdmissibleProof
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesCyclicVectorProof
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesShiftProof

/-! # Proof of finite generation of minimal principal series

The Harish-Chandra module of a minimal principal series of an inner-type real reductive group is
finitely generated over `U(𝔤_ℂ)`. The reduction
`minimalPrincipalSeriesFiniteGeneration_of_inputs` derives this from three inputs, each proved in
the Library: admissibility of normalized induction, a cyclic vector deep in the positive chamber,
and the shift of the exponent into that chamber.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- **Finite generation of minimal principal series** (Wallach 1988, 5.3.1–5.3.4, 5.4.2 and
5.5.5): in inner type, the Harish-Chandra module of a principal series for a minimal parabolic is
finitely generated over the complex enveloping algebra. -/
theorem minimalPrincipalSeriesFiniteGeneration :
    MinimalPrincipalSeriesFiniteGenerationStatement.{u, v, w} :=
  minimalPrincipalSeriesFiniteGeneration_of_inputs.{u, v, w}
    normalizedInductionAdmissible.{u, v, w}
    minimalPrincipalSeriesCyclicVector.{u, v, w}
    minimalPrincipalSeriesShift.{u, v, w}

end Langlands.RealReductive
