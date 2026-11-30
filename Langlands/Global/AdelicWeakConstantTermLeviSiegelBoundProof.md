# Siegel bound for weak constant terms on the Levi

`Langlands.Global.weakConstantTermLeviSiegelBound` proves
`Langlands.Global.WeakConstantTermLeviSiegelBoundStatement`, the Levi Siegel estimate of
Delorme, *On the spectral theorem of Langlands*, Lemma 3.8(ii), p. 14. The bound is for
norm-one points of an arbitrary Levi Siegel setup, with the square root of the Siegel
modulus at the specified positive torus coordinate and a power of the Levi logarithmic
height. The estimate is uniform under right multiplication by a compact subset of the
ambient adelic group and uses the maximal compact subgroup satisfying the Iwasawa
hypothesis in the statement.

The proof applies `weakConstantTermLeviSiegelBound_of_reduction` with two theorems.
`logSquareIntegrableSiegelDerivativeBounds` gives pointwise bounds for derivatives from
weighted square-integrability. The reduction obtains ambient chamber growth of the
constant term, passes it to the finite sum of unitary exponent terms and uses a recurrence
along an inverse ray in the split component to extend the estimate to the Levi
chamber. The restricted torus modulus gives the Levi square-root factor.
`siegelSetupConjugacy` supplies a rational left translate to the setup attached to the
standard parabolic family, preserving the modulus at the corresponding torus
coordinates. The reduction uses rational left invariance of the weak constant term,
preservation of the norm-one subgroup and a uniform height comparison under this
translate to obtain the bound on the original Siegel set. The reduction also treats
the zero-dimensional matrix embedding directly.
