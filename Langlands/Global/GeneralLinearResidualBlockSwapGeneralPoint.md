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

## The operator in the untwisted model

`blockSwapIntertwiningOperatorOnLine` specializes the adelic intertwining operator
to the source `blockShape r t`, the swapped target and the parameter \(z\lambda_1\).
In `blockSwapIntertwiningOperatorOnLine_eq_exp_mul`, its value at \(g\) is the
standard block-swap integral times \(\exp(-zc)\), where
`blockSwapLineTargetHeight` is the pairing \(c\) of \(w\lambda_1\) with the
target height of \(g\). The proof uses linearity of the transported parameter
and its height pairing, and transports the integral between radicals with the
same range.

`blockSwapIntertwiningLineSpan` is the complex span of the operator values
on \(\operatorname{Re} z>\sigma\). It decreases when \(\sigma\) increases.
For a cuspidal-pair section, `exists_finiteDimensional_blockSwapIntertwiningLineSpan`
gives a \(\sigma\) for which this span is finite dimensional. The proof applies
`intertwiningFiniteSpan` to the cuspidal-pair section and uses
`exists_isRegularParameter_lineParameter` to enter the regular region. The
span embeds in the span of the finite family given by `intertwiningFiniteSpan`.

## Meromorphic continuation

`exists_meromorphic_blockSwapStandardIntegral_of_any` has the same hypotheses
and gives \(\sigma\) such that for every adelic point \(g\) there is a
meromorphic \(M\) with \(M(z)\) equal to the standard block-swap integral
`blockSwapStandardIntegral` of the section at \((z\lambda_1,g)\) for
\(\operatorname{Re} z>\sigma\).

`exists_meromorphic_intertwiningOperator_on_line` continues the intertwining
operator at every point \(g\). Multiplying by the entire function \(\exp(zc)\)
cancels the target height factor and gives the continuation of the standard
block-swap integral.

## The standard parabolic family

`blockSwapLineFamilyParameter` restricts the direction \(\lambda_1\) along
the isomorphism from the standard parabolic of the source block index to
the scheme block parabolic. The target uses the block index with reversed
block sizes. The Levi isomorphisms transport the conjugation by the
block-swap point and the projection onto the target Levi. The composite
that defines the Weyl transport of a character commutes with the parabolic
isomorphisms, and the two pairs of radical embeddings have the same images
in \(\mathrm{GL}_{r+t+2}\).

`exists_blockSwapIntertwiningOperatorOnLine_eq_family` uses these identities
and `IsIwasawaCompact.intertwiningOperator_eq_of_transport` to compare the
operators at every parameter on the line. In the compact-height Gram
formula of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §II.2, this
gives the untwisted block-swap operator for a Weyl term presented by this
point and the transported Levi data.

## Origin

The module specializes absolute convergence, finite-dimensionality and
meromorphic continuation of intertwining operators to the two-block swap on the
line \(z\lambda_1\). See Bernstein and Lapid, *On the meromorphic continuation of
Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §2.2, Theorem 2.3 (3) and §8.2
(`bernstein-lapid-2024-meromorphic-continuation-eisenstein`).
