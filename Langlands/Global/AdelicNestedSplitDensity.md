# The split density in successive Levi coordinates

Fix two nested standard parabolics \(P_I\subseteq P_Q\). Use the
intrinsic standard parabolic of \(M_Q\) indexed by \(I\).
`relativeSplitCoordinateDensity` is the inverse parabolic modulus
of a positive split point, expressed in its relative coroot
coordinates. `nestedSplitDensity` shows that the density on the
ambient \(P_I\) split space at the sum of an outer and an intrinsic
split vector is the product of the two corresponding densities.

The two vectors lift to split points whose product is the lift of
their sum, by `nestedSplitHaarCoordinates` and injectivity of the
ambient parabolic embedding. For the outer vector, the half-modulus
of its lift to \(P_I\) equals the half-modulus of the same split
point in \(P_Q\). For the intrinsic vector, its image in \(M_Q\)
lies in the intrinsic norm-one subgroup, so the outer half-modulus
is one. The product identity for the half-moduli at a common
adelic point gives the intrinsic half-modulus as the remaining
factor. Multiplicativity of the character powers and the formula
as an inverse square give the density identity in \(\mathbb R_{\ge 0}\cup\{\infty\}\).
Both split densities take finite values.

This is the density compatibility used in successive applications
of the Iwasawa formula and normalized Levi restriction. See P.
Delorme, *On the spectral theorem of Langlands*, Advances in
Mathematics 426 (2023), 109107, journal p. 14, §3.3, (3.5)–(3.6) and
Lemma 3.8(iv), p. 24, (7.7), and pp. 28–29, (7.23) and the
normalized restriction after it.
