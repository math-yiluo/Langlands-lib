# Automorphy of normalized Levi slices

For an automorphic inducing function \(\phi\) on
\(U(\mathbb A) M(F)\backslash G(\mathbb A)\), fix a standard parabolic
\(P=MU\), a closed matrix embedding of \(G\), and a maximal compact \(K\)
with minimal-parabolic Iwasawa coverage. For every \(k\in K\), the function
\(\delta_P(m)^{-1/2}\phi(mk)\) is automorphic on
\(M(F)\backslash M(\mathbb A)\) for the restricted matrix embedding.
One maximal compact of \(M(F_\infty)\) works for all \(k\).
`StandardParabolicFamily.exists_leviCompact_isAutomorphicOn_normalizedLeviValue`
gives this conclusion, and `normalizedLeviSliceAutomorphy` proves
`NormalizedLeviSliceAutomorphyStatement`.

The proof first twists the ambient function by the negative half-modulus
parameter of \(P\) using the Iwasawa decomposition of \(P\) with \(K\).
The twist preserves left invariance under \(U(\mathbb A)M(F)\), smoothness,
compact finiteness, center finiteness and moderate growth. At \(mk\) the
Iwasawa height factor is \(\delta_P(m)^{-1/2}\) because the compact
argument has height zero. The modulus uses the adjoint determinant of
\(P\) restricted to \(M\). The determinant on \(\operatorname{Lie}M\) is
trivial, so this agrees with the determinant on \(\operatorname{Lie}U\).

`StandardParabolicFamily.exists_leviCompact_isAutomorphicOn_slices` gives
automorphy of the ordinary Levi restrictions \(m\mapsto\phi(mk)\) for one
maximal infinite Levi compact, with no twist in the input. This also applies
to the twisted input in the proof of the normalized result. Left rational
invariance comes from \(M(F)\)-invariance upstairs. The conjugated
pullback of the open finite stabilizer is open, and each archimedean
slice is a smooth pullback after translation. The finite Levi restriction
of the ambient enveloping center supplies a cofinite annihilator for all
archimedean slices at the chosen translate. The height of the restricted
matrix embedding controls the growth after translation by this fixed
compact point.

For compact finiteness, a radical
conjugate of one maximal infinite Levi compact lies in the infinite
part of \(K\). Conjugating within the infinite part of \(K\) by the
infinite coordinate of \(k\) accounts for the position of the right
translate. The finite coordinate commutes with this conjugation, and
left radical invariance removes the radical factors.
This puts the Levi translates in a linear image of the finite-dimensional
ambient compact span.

The normalized slice and center restriction are from C. Mœglin and
J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*,
Cambridge University Press, 1995, I.2.17, printed pp. 37–38, chapter PDF
pp. 20–21. The retained chapter is
`moeglin-waldspurger-1995-growth-and-constant-terms` (SHA-256
`296dcb3e7170bb0c2689cf0c79136a43cd86976df2b4c51f027cf9365f7fe988`).
