# Changing the group of a framed torsor

Let \(\varphi:H\to G\) be a homomorphism of affine group schemes over
\(k[[t]]\), with \(G\) flat and locally of finite presentation. Given
existence of contracted products in the form `TwistedTorsorStatement`,
`Langlands.GroupScheme.Loop.mapGroupOfTwists` gives a natural map
\(\operatorname{Gr}_H\to\operatorname{Gr}_G\). This is the change of
structure group in the framed torsor description of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.1, p. 39.

`Framed.Extends` relates two framed torsors when a map along the
base change of \(\varphi\) carries the first punctured section to the
second. Such a target exists by `Along.exists_extension`, taking the
image of the section as its frame. An isomorphism of sources preserving
the frames induces an isomorphism of targets with the same property by
`Along.compare`. Hence `extendClass` gives a well-defined map on
isomorphism classes and `extendClass_eq` computes it using any such
target.

For naturality, pull back the equivariant map along the change of
discs, then change the acting groups by the comparison isomorphisms.
Naturality of the comparison for iterated pullback identifies the
homomorphism, and the two projections of the pullback determine the
new frame. Identity and composition hold because the respective maps
of torsors witness `Framed.Extends`. If \(H\) is also flat and locally
of finite presentation, `extendClass_ofLoop` computes the result on a
loop representative \(g\) as the framed class for \(\varphi(g)\), using
the homomorphism itself between regular torsors.
