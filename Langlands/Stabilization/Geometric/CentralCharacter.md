# The central character on a global K-group

James Arthur, *A stable trace formula I. General expansions*, §1,
pp. 13–14 and §4, pp. 55–56, takes a common induced central torus
\(Z\) with an automorphic character \(\zeta\). For a `GlobalCentralTorus`
the type `Character` stores a continuous homomorphism
\[
    \zeta: Z(\mathbb A_F)\longrightarrow \mathbb C^\times
\]
trivial on the image of the principal map \(Z(F)\to Z(\mathbb A_F)\).
Thus it is specified on representatives of \(Z(\mathbb A_F)/Z(F)\).
`IsUnitary` expresses the additional condition that each value has
absolute value one.

For each place \(v\), `atPlace` composes this homomorphism with the
continuous inclusion that puts a point at \(v\) and the identity at
the other places. To evaluate it on the chosen local model,
`toPlacePoints` first uses the inverse of the torus identification in
`GlobalCentralTorus`, then the base-change equivalence on points and
the comparison of the two presentations of the completion.
`localCharacter` is the resulting multiplicative map on that model.
For a finite \(V\), `onPlaces` is
\[
     \zeta_V((z_v)_{v\in V})=\prod_{v\in V}\zeta_v(z_v).
\]
These are the characters themselves. The equivariance of test functions
uses the inverse character.

`embedAt` maps \(Z_V\) into any tuple of local components, whereas
`embedAdeles` uses one global component. `rationalAt` localizes points of
the common torus diagonally. For a Levi embedding equipped with an
identification \(e:W\simeq Z\) of the chosen central tori,
`GlobalLeviEmbedding.Center.RespectsCharacter` says that the character
on \(W(\mathbb A_F)\) is \(\zeta\circ e_{\mathbb A_F}\).
