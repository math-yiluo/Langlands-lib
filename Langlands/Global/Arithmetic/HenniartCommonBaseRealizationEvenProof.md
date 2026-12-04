# Even real degree of the common CM base

`Langlands.Global.henniartCommonBaseRealizationEven` proves
`HenniartCommonBaseRealizationEvenStatement.{uF}`. It uses the common-base
construction of `henniartCommonBaseRealization`. Inside the CM rational
Galois model `cmModel p Ω`, the common base is the preimage
`modelField p Ω (cmModel p Ω) F.Carrier` of the given local base. The model
contains `sqrtPos p Ω`, a square root of the positive rational `posSq p Ω`.
The image of the square root lies in the copy of `ℚ_[p]` and therefore in
the local base. A rational square root would give a square root in the
splitting field of `basePolynomial p Ω`, contradicting `posSq_not_isSquare`.

`Harris.hasEvenRealDegree_of_sq_pos` now gives even real degree, using
the inclusion of the real quadratic subfield in the maximal totally
real subfield of the common base. This is the degree argument from
`henniartCyclicCommonBaseRealizationEven`, following Henniart 2001, §5.1.
`CMRealization.pairedPlaceConfiguration_of_le` supplies the configurations
for every subextension. Their distinguished places agree because they
come from the same embedding of the common base. Their completion
comparisons agree on the common base by the defining embedding equation.
