# Transfer of the neutral degree under Levi differentiation

`faceRayLeviDerivativeTransfer` compares two face expansions at identity
compact factors. For each of their neutral frequencies, the samples of
the second expansion are right Lie derivatives of the samples of the
first. When a degree bounds the neutral ray polynomials, assume the
corresponding samples converge uniformly on compact sets to the
coefficients of that degree.

A degree bound \(d\) for the first expansion transfers to the second.
At degree \(d\), right differentiation of each coefficient gives the
corresponding coefficient of the differentiated expansion. A frequency
whose degree-\(d\) coefficient vanishes identically in the first
expansion has a vanishing degree-\(d\) coefficient in the second.

The proof restricts both families to a compact segment of each right
one-parameter curve and applies the derivative limit theorem. Above
degree \(d\), the derivative of the first coefficient is zero, so the
highest term of the second expansion vanishes. Descending in degree
yields the desired bound and the identity at \(d\).

The differentiation of face coefficients is used in Langlands, *On the
classification of irreducible representations of real algebraic groups*
(1973), §4, equations (4.6)–(4.8) in the UBC typesetting. This argument
uses compact-uniform convergence to identify the derivative.
