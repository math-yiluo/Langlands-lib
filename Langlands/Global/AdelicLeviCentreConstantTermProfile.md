# The constant-term exponent labels under the Levi centre action

The module `Langlands.Global.AdelicLeviCentreConstantTermProfile` shows that a
Levi-centre derivative keeps the split-orbit description of a lower constant term. Fix
a standard parabolic family of \(G\), standard indices \(R \le P\), and a compact
subgroup \(K\) of \(G(\mathbb A)\) in Iwasawa position for \(P\) (`IsIwasawaCompact`). Let
\(z\) lie in the centre of the enveloping algebra of the Levi \(M_P\). Let \(\varphi\) be
smooth on \(G(\mathbb A)\) (`IsAdelicSmoothFunction`). Assume that \(\varphi\) and
\(d\varphi\) are left invariant under \(U_P(\mathbb A)M_P(F)\), and that \(d\varphi\) is
obtained from \(\varphi\) by the left increment of \(z\) along
\(M_P(F_\infty) \to G(\mathbb A)\) (`HasLeviCentreLeftAction`).

## Statements

`constantTerm_hasSplitOrbitProfile_leviCentre`. Suppose the constant term of
\(\varphi\) along \(R\) has a split-orbit profile with a finite set \(E\) of frequencies
and polynomial degree bound \(n\) (`HasSplitOrbitProfile`). Then the constant term of
\(d\varphi\) along \(R\) has a split-orbit profile with the same \(E\) and \(n\).

`exists_constantTerm_leviCentre_decomposition`. Suppose the constant term of
\(\varphi\) along \(R\) is a finite sum \(\sum_i v_i\), where each \(v_i\) has a polynomial
orbit (`HasPolynomialOrbit`) with exponent \(\lambda_i\) and degree bound \(n\). Then the
constant term of \(d\varphi\) along \(R\) is a sum \(\sum_i v'_i\) indexed by the same
labels, with each \(v'_i\) having a polynomial orbit with the same exponent
\(\lambda_i\) and degree bound \(n\).

Both statements take the smoothness data of \(G\) and \(M_P\) and the compact subgroup
\(K\) as explicit hypotheses.

## Proof

The profile condition is checked at each point \(g = q k\), written by the Iwasawa
decomposition with \(q\) in \(P(\mathbb A)\) and \(k \in K\). Let \(a\) be the
pushforward of \(z\) to the enveloping algebra of \(G\), conjugated by the inverse of
the infinite part of \(k\). On the coset \(P(\mathbb A)k\), \(d\varphi\) agrees with the
right derivative \(f\) of \(\varphi\) by \(a\). Write a point of \(P(\mathbb A)\) as a
unipotent point times a Levi point
(`ParabolicSliceAutomorphy.exists_map_eq_radical_mul_leviProjection`). Both
\(d\varphi\) and \(f\) are invariant under \(U_P(\mathbb A)\). On the Levi slice they
agree by `HasLeviCentreLeftAction.rightEnveloping_on_slice`. Since \(R \le P\), the
unipotent radical of \(R\) lies in \(P(\mathbb A)\) (`le_iff_range_le`). The two constant
terms along \(R\) therefore agree on the points of the split component times \(g\).

The right derivative by a fixed enveloping element preserves the split-orbit profile
of the constant term together with its frequencies and degree bound
(`constantTerm_hasSplitOrbitProfile_enveloping`). This proves the first statement. For
the second, the profile assembled from the given decomposition
(`hasSplitOrbitProfile_of_decomposition`) passes through the first statement. It is
then split again with the same labels by
`HasSplitOrbitProfile.exists_decomposition_with_labels`.
