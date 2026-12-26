# The central determinant in Levi height coordinates

Let \(X\) be a presented rational parabolic with Levi \(M\) in a connected
reductive group \(G\) over a number field \(F\). Write \(V\) for the height
space of \(M\) in the coordinates of \(X\), and \(U\) for
`RealCharacterDual F G`. The linear map `LeviHeight.centralEmbedding`
identifies \(U\) with `centralHeights X` in \(V\). This gives a direct
comparison between the two determinants used in the discrete terms of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.5.1, pp. 1205–1206.

## Identifying the ambient heights

Restriction of rational characters from \(G\) to its split component is
injective with finite-index image. The resulting isomorphism on real duals
is `realCharacterDualRestrictionEquiv`. The embedding first uses its inverse,
then the map of real duals induced by `splitCentreParabolicLift`, and finally
the coordinates of \(X\). The lift factors through \(M\).

For a Levi point \(m\) with image \(z\) in the positive split centre of \(G\),
`centralEmbedding_log` sends \(H_G(z)\) to \(H_M(m)\). Every vector of \(U\)
is \(H_G(z)\) for such a \(z\) by `positiveCentreLogEquiv`, and every such
\(z\) lifts to the Levi. Applying the character map of the parabolic inclusion
recovers \(H_G(z)\) from the parabolic logarithm. Injectivity of the coordinate
map therefore gives `centralEmbedding_injective`. The description of the
generators of `centralHeights` gives `range_centralEmbedding`.

For a normalized datum \(B\) with geometric twist \(\theta\) and a rational
twisted normalizer \(u=d\theta\), `action_centralEmbedding` intertwines
\(T=B.\theta_a\) with the height action \(L\) of \(u\). Indeed \(\theta z\)
is still central, so conjugation by \(d\) fixes it. Now use the transport
property of the height action and `Datum.log_θ`.

## One central factor

Put \(W=\mathfrak a_G\subset V\) and
\(Z=\mathfrak a_{\widetilde G}=W\cap\ker(L-1)\), using the fixed-space
identity of `leviHeightAction`. The definition `fullDet` uses the quotient
by \(Z\). The theorem `abs_fullDet` gives

\[
 |\det(L-1\mid V/Z)|
 = |\det(1-T\mid U/\ker(1-T))|\;|\det(L-1\mid V/W)|.
\]

The linear algebra lemma `abs_quotientDet_of_embedding` uses
`ProperLevi.quotientDet_mul` for \(Z\le W\le V\). The embedding induces an
isomorphism \(U/\ker(1-T)\simeq W/Z\) carrying the negative of the central
quotient map to the restriction of \(L-1\). Taking absolute values removes
the sign. The central determinant is positive because \(T\) has finite
order. Thus `fullDet_ne_zero_iff` identifies nonvanishing of the full
determinant with Mœglin–Waldspurger regularity.

The pointwise identity `coefficient_mul_test` multiplies the class coefficient
by `Datum.test` and applies `abs_fullDet`. In front of the Fourier phase and
the original test value the resulting factor is

\[
 |N_{G(F)}(M(F))/M(F)|^{-1}\,|\det(L-1\mid V/Z)|^{-1}.
\]

In particular `Datum.test_apply` supplies the inverse central determinant
exactly once. The expression is an identity of scalars, with the usual
nonzero denominator on regular classes. The reciprocal Weyl order follows
the orbit normalization explained in `ProperRealization`, correcting the
multiplier printed on p. 1205. See also Labesse and Waldspurger, *La formule
des traces tordue d'après le Friday Morning Seminar*, arXiv:1204.2888,
*Formules explicites*, *Développement spectral fin*, proposition
`spectrediscret` and the subsequent renormalization by \(j(\widetilde G)^{-1}\).
