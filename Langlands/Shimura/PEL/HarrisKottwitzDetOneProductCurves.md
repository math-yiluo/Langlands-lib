# Differentiating along the determinant-one product

A real Lie direction of `HarrisDetOneProduct` is a tuple of traceless
matrices skew-adjoint for the local signatures. The inclusion
`harrisDetOneProductLieDirection` views that tuple as a direction in the
Harris real form. The curve `harrisDetOneProductExpCurve` takes the
exponential in each determinant-one factor.

The inclusion of the product sends this curve to the Harris unitary
exponential. Both curves have the same matrix in every coordinate by
`signatureDetOneLieCurve_matrix` and the Harris exponential formula.
Under the norm-one group chart, differentiating the resulting orbit
curve therefore gives the original derived action evaluated on the
traceless direction. This is
`NormOneRealRepresentation.differentiates_detOneProduct`.
