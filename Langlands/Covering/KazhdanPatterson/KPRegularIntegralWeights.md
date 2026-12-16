# Spherical isolation with integral spectral weights

`kpRegularIntegralWeights` proves `KPRegularIntegralWeightsStatement`. It
extends the spherical isolation in `KPFixedCentreRegularRay`, motivated by
removing the regular place from the trace comparison in Flicker and Kazhdan,
*Metaplectic correspondence*, §§19–20.

Suppose two regular weight comparisons use the same multisets of exponent
tuples and the same positive pullback degrees. In the first comparison all
spectral coefficients are nonnegative integers and the source coefficient
is complex. In the second comparison the coefficients are arbitrary complex
numbers, and every spectral coefficient which is nonzero has nonzero
coefficient in the first comparison. Assume Weyl Jacquet support, a spherical
source, and a common coordinate product of the powered inducing tuples at
indices with nonzero second coefficient and nonempty exponent multiset.
Then the second source coefficient equals the summable total of the second
spectral coefficients on spherical indices with the same powered parameter
as the source. Both comparisons are hypotheses.

## The source coefficient

`HasKPRegularWeightComparison.clear_spectral_weights` assumes only a nonempty
source multiset and a uniform positive cardinality bound in addition to the
first comparison. It finds one positive integer by which to multiply every
coefficient so that all are nonnegative integers.

As in `KPFixedCentreRegularRay`, evaluate on positive multiples of
$(r,r-1,\ldots,0)$ and pad the resulting multisets of nonzero complex numbers
by zeros to a common tuple length $n$. This gives power trace identities
with source tuple $u\ne 0$, source coefficient $b$, spectral tuples $x_i$ and
spectral weights $c_i\in\mathbb N$. Scale all tuples by the reciprocal of a
nonzero source coordinate. The identities persist since the $k$th power
traces scale by the same $k$th power.

The exterior mass argument is adapted from `KPFixedCentreMomentFiniteness`.
The first $n$ absolutely convergent sums and `uniformPowerSumLowerBound` give
summability of $c_i\min(\|x_i\|,1)^n$. Outside a finite set, the active
scaled tuples have norm less than one and their power traces tend to zero in
sum by dominated convergence. The finite remainder minus the source tends
to zero. Drop individual coordinates of modulus less than one, then use
`sum_pow_mul_eval_eq_zero_of_tendsto` at exponent zero. The total spectral
weight of coordinates of modulus at least one equals $b$ times the number
of such source coordinates. That number is positive by the scaling and
therefore clears the denominator.

## Isolation

Weyl Jacquet support bounds the cardinalities and makes the source multiset
nonempty. Apply `HasKPRegularWeightComparison.finite` after multiplication
by the common denominator. It follows that the second comparison has only
finitely many active terms after setting the coefficients at empty multisets
to zero. This preserves every regular trace and every spherical coefficient.
`hasSum_kpRegular_sourceSpectrum` now isolates the powered source parameter.
