# Complex exponentials of individual complex abelian schemes

Let `A` be an abelian scheme over `Spec ℂ`.

The evaluation `complexLocalValue A p U a` agrees with
`localValue A.X U a p.toMul` from `SmoothSchemeTangent` by
`complexLocalValue_eq`. The lemma `isClosed_one` uses Mathlib's
`pointEquivClosedPoint` over `ℂ` to show that the identity point has closed
image.

The theorem `exists_analyticExponential` constructs a `ComplexExponential A`
of dimension `g` using `exists_hasRelativeDimension_of_field`. With
`smoothSchemePointCharts` and `GroupScheme.smoothPointLieGroup`, the actual
point group is a commutative complex Lie group modelled on `Fin g → ℂ`.
The theorem `exists_complexLieGroupExponential` gives an analytic
homomorphism whose chart derivative at zero is the identity and which agrees
near zero with an open partial homeomorphism. The lemmas of
`ComplexExponentialTopology` use this local homeomorphism to obtain
continuity, openness and discreteness of the kernel. Compactness and
divisibility give surjectivity, and compactness of the quotient yields
real spanning of the kernel.

The linear map `curveDerivationMap` of the exponential takes `Fin g → ℂ` to
the point derivations of the stalk at the identity. Its injectivity follows
from the identity chart derivative, and `finrank_derivations` gives equality of
dimensions. Its linear equivalence followed by the inverse of
`Picard.tangentDerivationsLinearEquiv` gives the algebraic Lie coordinates.
The definition of `tangentSpaceAtPointDerivationEquiv` then identifies
`complexTangentValue` on any section at the identity with the directional
derivative of its local evaluation along the exponential. The chain rule
along `z ↦ z • v` gives the normalization. The holomorphy condition follows
from `contMDiffAt_of_pointEval` along the analytic exponential and
`ContDiffAt.analyticAt`.

`analyticExponential A` is the chosen exponential, with
`analyticExponential_dimension`, `analyticExponential_contMDiff` and
`analyticExponential_hasFDerivAt` its recorded properties.

The objectwise target comes from the tangent-space quotient described by
J. S. Milne, *Introduction to Shimura Varieties*, §6, printed p. 319 (PDF
p. 331), before Theorem 6.8. Literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
