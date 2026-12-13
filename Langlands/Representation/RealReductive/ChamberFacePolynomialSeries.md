# Polynomial coefficients of the face continuation

`HasChamberFacePolynomialSeries` expresses the scalar absolute expansion on a
face tube in terms of one polynomial per active exponent. The polynomials have
a common total-degree bound. At each fixed active coordinate, their evaluations
are holomorphic functions of the face parameters.

The monodromy series in `ChamberFaceAbsoluteSeries` indexes a term by a period
block and a Taylor multi-index. For each exponent and block, the exponent
determines the Taylor multi-index by subtraction of the base weight. Its fiber
is therefore finite. The proof writes the binomial factors as ordinary
polynomials, applies the scalar functional to their coefficients, and sums
the polynomials over these finite fibers. Absolute summability permits the
same regrouping in the sum of the series. A finite set of base weights covers
the resulting support by nonnegative integer shifts.

This exponent indexing prepares the coefficient comparison in the face
expansion of Casselman and Miličić, *Asymptotic behavior of matrix coefficients
of admissible representations*, Duke Math. J. 49 (1982), §6.

`HasChamberFacePolynomialSeriesOn` retains the collection of parameter
sets with summable majorants. For fixed active argument and functional,
multiply the original bound by the operator norm and sum on the fibers
of the active exponent map. These bounds are summable by regrouping the
absolutely convergent real series. The triangle inequality gives the
required estimate, uniformly on the same parameter set. Taking the
empty collection recovers the version with pointwise summability.
