# Determinant polynomials in splitting charts

`pencil` forms the determinant of a linear combination of a finite family of square matrices with indeterminate coefficients. The polynomial commutes with coefficient maps, evaluates to the determinant of the corresponding sum and is unchanged by transposing all the matrices.

For a central simple algebra of dimension $n^2$, two realizations by $n$ by $n$ matrices inducing the same embedding on the centre give the same polynomial over an infinite field. In `pencil_eq`, scalar extension of either realization is injective by simplicity and bijective by dimension. The formula `reducedNorm_eq_chart_det_fintype` identifies the two determinants at each coefficient tuple with the reduced norm of the same element. Polynomial extensionality gives the result. This comparison permits changing splitting charts before reducing a determinant polynomial.
