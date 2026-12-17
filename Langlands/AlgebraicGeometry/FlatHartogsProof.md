# Extending morphisms by flat base change of global sections

`flatHartogs` proves `FlatHartogsStatement`. The extension in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 2.1.1, p. 30,
uses codimension three in the total space of the source group. Here
we impose codimension at least two on the complement of \(U\) in the
normal integral affine base \(S\), and use flatness to pass from \(S\)
to \(X\). The argument allows a disconnected \(X\).

The equality `ringKrullDim_stalk_eq_coheight` puts the generic point and
every point of height one in \(U\). In particular \(U\) is dense and its
inclusion is schematically dominant since the base is reduced.

For a function on \(U\), its generic germ lies in the image of every
height-one local ring, as witnessed by its germ at that point.
`IsAffineOpen.exists_germ_eq_of_forall_coheight_eq_one` on the whole
base gives a global function with that generic germ. Injectivity of
the germ map on the integral scheme identifies its restriction with
the original function. The same injectivity gives uniqueness. Hence
restriction \(\Gamma(S)\to\Gamma(U)\) is an isomorphism.

The open is quasi-compact and quasi-separated by noetherianity.
`stacks_isPushout_appTop_of_flat` makes the square of global sections
for \(X_U\to X\) a pushout, since \(X\to S\) is flat and both \(X\)
and \(S\) are affine. In particular,
\[
\Gamma(X_U)\simeq \Gamma(X)\otimes_{\Gamma(S)}\Gamma(U),
\]
so restriction on \(X\) is an isomorphism too.

Given a morphism \(X_U\to Y_U\) over \(U\), project it to the affine
target \(Y\). Compose the resulting ring map with the inverse restriction
and apply the spectrum construction to obtain \(X\to Y\). Cancellation
against the isomorphism on functions checks both uniqueness and
compatibility with the map to \(S\). The universal property of the
pullback identifies the restriction with the given map over \(U\).
