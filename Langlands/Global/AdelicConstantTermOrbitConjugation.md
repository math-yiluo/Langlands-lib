# Rational conjugation of constant terms and their polynomial orbits

Let \(P_Q'\) and \(P_J\) be parabolics in two standard families of the
same group over a number field. A rational point \(g\) and a
homomorphism \(j:P_Q'\to P_J\) identify the composite embedding of
\(P_Q'\) into the ambient group under conjugation by \(g\). Assume a
homomorphism of split components \(A_Q'\to A_J\) commutes with \(j\)
and their inclusions into the parabolics.

`PolynomialOrbitConjugationStatement` and `polynomialOrbitConjugation`
transport an unnormalized polynomial orbit for a label \(\eta\) along
\(P_J\) to the orbit for \(j^*\eta\) along \(P_Q'\). The function is
left translated by the principal adelic point of \(g\) and the degree
bound remains the same. Functoriality of the intrinsic positive
subgroup sends a positive test point to a positive point of \(A_J\).
The ambient shifts are related by the given conjugation. Pullback of
character parameters gives the scalar factor for the new shift.
The logarithm changes by the real-linear map induced by \(j\), so
composition with that map preserves polynomial degree.

`constantTerm_eq_of_radicalConjugation` assumes the all-test radical
image of \(P_Q'\) is the pullback of that of \(P_J\) along the same
inner automorphism. It identifies the two constant terms of a
continuous rational-invariant function by left translation by \(g\).
The proof compares the representative formulas with the descended
normalized averages and uses `constantTerm_comap_innerIso` for
transport of their quotient measures.

The constant-term comparison implements rational covariance for the
average in Lapid, *On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, §2, printed p. 311. The companion
orbit comparison uses the exponential-polynomial expansion (1) of
that section and the linear pullback of log coordinates.
