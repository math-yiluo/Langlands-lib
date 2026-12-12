# The complex inducing weights in the rank-two Whittaker expression

`KPRankTwoAdelicCoverData.gaussComplexSplitting` lifts each complex linear
group using coefficient coordinate \(1\) in the arithmetic product
isomorphism. Its projection is the inverse of the complex completion
isomorphism on matrices. The local homeomorphism property of the cover
and openness of the power map give continuity. After adelic embedding
the lift projects to the insertion at that place.

`kpRankTwoGaussComplexWeight_eq` computes the normalized
weight \((\omega_*\delta_B^{1/2})_v\) occurring in Kazhdan and Patterson,
*Metaplectic forms*, §II.3, p. 130. The formula applies to any product
coordinates that respect the coefficient inclusion and the chosen complex
splitting. In those coordinates a lifted
diagonal is the product of a central coefficient and a split lifted
diagonal. Its coefficient contributes the genuine character. The split
lift belongs to the power center after adelic embedding, so its
quasicharacter value is given by the twist of the inducing character.
`kpRankTwoGaussComplexDiagonalWeight_eq` gives its principal-series
weight at the shifted exponents, including the half modulus.
