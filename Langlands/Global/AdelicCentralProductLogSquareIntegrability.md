# Extending logarithmically weighted square integrability through the positive centre

Take a group over a number field with a closed matrix embedding of positive
size. Use the product chart \(A_G^+\times G(F)\backslash G(\mathbb A)^1\)
from a central split torus whose character restriction is injective with
finite-index image. Suppose the magnitude of a continuous rational-invariant
function at \((a,q)\) is bounded by \((1+\|\log a\|)^d |b(q)|\). Assume that
\(b(q)\sigma_{[G]}(q)^{-m}\) is square integrable on the norm-one quotient,
where the closed embedding defines the logarithmic height and the height
of \(q\) is evaluated under the norm-one quotient inclusion.
`centralProductLogSquareIntegrability` proves square integrability against
the full quotient logarithmic weight with exponent \(m+d+r\), where \(r\)
is the dimension of the positive central component.

Haar measure in the central logarithm chart is a positive scalar multiple
of Lebesgue measure. The square of the residual factor
\((1+\|\log a\|)^{-r}\) is integrable there because it is dominated by
the product of the inverse squares of \(1+|x_j|\) in the individual real
coordinates. Each of these inverse squares is integrable by translation
and reflection of the integral of \(t^{-2}\) over \((1,\infty)\).

The full quotient height simultaneously controls the norm-one height and
\(1+\|\log a\|\). The full weight can therefore dominate the norm-one
weight, absorb the polynomial factor, and supply the residual integrable
central factor. The product of its squared majorant and the squared weighted
norm-one majorant is integrable for the quotient Haar product given by
`PositiveRealTorus.measurePreserving_rationalQuotientDecomposition`.

For a connected reductive group, `isLogSquareIntegrableAutomorphicForm_of_normOne`
uses the canonical split torus and applies the estimate with \(d=0\) to an
automorphic function with a unitary split-centre character. Its magnitude is
constant under the split centre, so the majorant is the magnitude of its
norm-one restriction. The conclusion is the weighted square-integrability of
the form itself, the order-zero condition used in Delorme's Proposition 3.5.
The product chart is the specialization at \(P=G\) of the unnumbered
factorization on p. 6. The quotient height uses the infimum in (2.6) and the
logarithmic convention after (2.7) on p. 8. [Patrick Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107](https://doi.org/10.1016/j.aim.2023.109107).
