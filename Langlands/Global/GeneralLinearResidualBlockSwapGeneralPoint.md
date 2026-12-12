# The two-block swap at every adelic point

The setting is that of `GeneralLinearResidualBlockSwapLineContinuation`. On
\(\mathrm{GL}_{r+t+2}\) the source parabolic has block sizes \(r+1,t+1\). The
Weyl point is `blockSwapPoint` and the line of source parameters is
\(z\lambda_1\) for `lineParameter F r t`. The results below hold at every
adelic point \(g\), not only at points of the standard maximal compact
subgroup. The value at a single point does not determine an element of the
target induced space. Pairings over the target Levi quotient, for example,
use the values at all of its points.

## Integrality outside a finite set

`IsIntegralOutside S g` says that the component \(g_v\) of an adelic point
\(g\) of \(\mathrm{GL}_n\) lies in \(\mathrm{GL}_n(\mathcal O_v)\) at every
finite place \(v\notin S\). This is the integrality condition on the point in
`blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul`.

- `IsIntegralOutside.mono`: the condition passes to larger sets.
- `isIntegralOutside_of_mem_standardCompact`: points of the standard maximal
  compact subgroup satisfy it for every \(S\).
- `exists_isIntegralOutside`: given a finite set \(S\) and finitely many
  adelic points, some finite \(S'\supseteq S\) works for all of them.
  Each point is integral at all but finitely many places by
  `FiniteAdelicGL.eventually_localIntegral`, and \(S'\) is \(S\) together with
  the finitely many exceptional places.

## Integrability of the twisted kernel

`integrable_blockSwapMatrixIntegrand_of_integrable` takes ranges of the source
and target radicals equal to the two-block unipotent subgroups of the swap.
If the intertwining integrand at \((\lambda,g)\) is integrable for
`intertwiningMeasure`, then the matrix integrand `blockSwapMatrixIntegrand` is
integrable for the rectangle measure. The proof follows
`intertwiningIntegral_blockSwap` and `intertwiningIntegral_blockSwap_matrix`
with integrability in place of integrals. The rational intersection is
trivial, so the quotient measure is the image of the normalized Haar measure
of the target radical under a measurable embedding. The matrix coordinates of
the radical carry that Haar measure to the rectangle measure
(`rectangleMeasure_eq_map'`).

`exists_integrable_blockSwapTwistedKernel_of_any` assumes a cuspidal-pair
section `IsSection T T' φ` over a number field whose additive adele quotient
is compact. It gives \(\sigma\) such that for \(\operatorname{Re} z>\sigma\)
and every adelic point \(g\) the twisted kernel
\(Y\mapsto\varphi_z(w\,u'(Y)\,g)\) (`blockSwapTwistedKernel`) is integrable for
the rectangle measure. The proof supplies the inputs of the line continuation
to the Library's `intertwiningIntegrability`, which gives a regularity bound
\(R\) for integrability at every point. The line \(z\lambda_1\) is regular
beyond \(R\) for large \(\operatorname{Re} z\). The transfer above and
`blockSwapMatrixIntegrand_eq_blockSwapTwistedKernel` convert to the twisted
kernel.

## Meromorphic continuation

`exists_meromorphic_blockSwapStandardIntegral_of_any` has the same hypotheses
and gives \(\sigma\) such that for every adelic point \(g\) there is a
meromorphic \(M\) with \(M(z)\) equal to the standard block-swap integral
`blockSwapStandardIntegral` of the section at \((z\lambda_1,g)\) for
\(\operatorname{Re} z>\sigma\).

The proof is that of `exists_meromorphic_blockSwapStandardIntegral` with one
change. `exists_meromorphic_intertwiningOperator_on_line` continues the
intertwining operator at every point \(g\). The operator is the height power
\(m_Q(g)^{-w(z\lambda_1)}\) times the intertwining integral. By linearity of
`weylParameter` and `complexParameterPairing`, the height power equals
\(\exp(-zc)\), where \(c\) is the pairing of \(w\lambda_1\) with the height of
\(g\). The continuation of the integral is therefore the continuation of the
operator times the entire function \(\exp(zc)\). The integral transport for
equal radical ranges then gives the standard block-swap integral, as in the
compact case.

## Origin

Absolute convergence and meromorphic continuation of intertwining operators
at every point of \(G(\mathbb A)\): Bernstein and Lapid, *On the meromorphic
continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §2.2 and
Theorem 2.3 (3) (`bernstein-lapid-2024-meromorphic-continuation-eisenstein`).
This module specializes those results to the two-block swap on the line
\(z\lambda_1\).
