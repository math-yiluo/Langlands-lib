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
