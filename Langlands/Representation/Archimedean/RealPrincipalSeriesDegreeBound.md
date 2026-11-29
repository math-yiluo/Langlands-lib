# A polynomial degree bound for scalar real principal series

The module proves `realPrincipalSeriesDegreeBound` of type
`RealPrincipalSeriesDegreeBoundStatement`. Assume the quantitative compact
Dirac assertion `RealStandardCompactDiracStatement` for scalar real principal
series. For rank-matched inducing characters and any compact and Lie
intertwiner `f` from the compact-finite principal series to genuine smooth
vectors of a jointly continuous Banach representation, the target Banach norm
on the degree-`N` layer is bounded by `C (1 + N)^d` times the compact profile
supremum norm. The constants may depend on the source and target data and `f`.

The sign character of the Dirac assertion is expressed as a monoid homomorphism
to complex units using the position characters. Work in the intersection of the
profile range and `continuousDegree n N`, a finite-dimensional normed space.
`realStandardCompactOrbitSynthesis` and `leftConvolution_mem_inputDegree` make
convolution by the scaled translated Dirac seed an endomorphism of this space.
By `orthogonalDiracConvolution`, its distance from the identity is at most
`B K t^(-δ) (1 + N)^2`. A polynomial choice of `t` in `1 + N` makes this
at most `1/2`. The endomorphism is then injective and hence surjective, and a
preimage has norm at most twice the norm of the original profile.

Reconstruct the vector from this preimage by compact orbit synthesis. The
polynomial height of the diagonal element and polynomial size of the Dirac
normalizing scalar bound its target norm. This is the polynomial control of
compact generation used in the principal-series argument of Bernstein and
Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §8 and
Appendix A, expressed here in the matrix-entry degree filtration.
