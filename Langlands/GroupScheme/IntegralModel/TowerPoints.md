# Rational and integral points in a tower of fields

Let $F\subset E\subset L$ be a tower of fields and $G$ a group scheme over
$F$. The homomorphism `rationalTowerExtend` takes a rational point of $G_E$
to a rational point of $G_L$. On the two sides `baseChangeCoeffEquiv`
identifies rational points with points of the same $G$ with coefficients
in $E$ and $L$ respectively. The middle map is induced by the coefficient
inclusion $E\to L$.

Suppose $G$ is affine. The coordinates of an extended point are obtained
by applying the inclusion to each coordinate. Similarly, iteration of the
point action of an $F$-automorphism $\sigma$ of $L$ applies the corresponding
power of $\sigma$ to the coordinates. Thus, when the elements of $L$ fixed
by $\sigma^n$ are exactly the image of $E$, the fixed points of the $n$th
iterate are precisely the image of `rationalTowerExtend`
(`rationalConjugate_iterate_eq_iff`). To descend a fixed point, restrict
the codomain of its coordinate homomorphism to the range of $E\to L$,
then use the algebra equivalence between $E$ and this range.

Now suppose the fields carry compatible valuations and $M$ is an integral
model over the integers of $F$. The lemma
`mem_baseChangeValued_iff_evaluation` tests membership in the image of
integral points after valued base change by evaluating the generic
coordinates of $M$. In `mem_integralPoints_rationalTowerExtend_iff` the
two membership conditions over $E$ and $L$ are therefore equivalent by
$E\cap\mathcal O_L=\mathcal O_E$. The argument uses the same original
model and its generic identification in both tests.

These are tower versions of affine fixed-point descent and the integral
point test in `GaloisPointDescent` and `IntegralPointDescent`. They allow
one to descend representatives and compare integral subgroups in local
Picard counts over the fields fixed by Frobenius powers, as motivated by
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.14 and 8.2.10.
