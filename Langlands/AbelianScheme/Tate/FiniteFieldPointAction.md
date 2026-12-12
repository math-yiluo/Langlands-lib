# Finite fields of equivariance for geometric Tate maps

Let $b:D\to S$ be a morphism of schemes, and let an isomorphism $e$ identify
a group scheme $X$ over $D$ with the base change of $G$ over $S$.
`modelPointsEquiv` identifies sections of $X$ with $D$-points of $G$ by
postcomposition with $e$ and the pullback adjunction. On underlying scheme
maps this amounts to composition with `modelProjection e`.

An endomorphism $\sigma$ of $D$ over $S$ acts on these sections by transporting
precomposition on the points of $G$. For commutative groups, `modelTateAction`
is the resulting endomorphism of the rational prime-adic Tate module.
`modelTateEquiv_action` compares it with precomposition on the Tate module of
$G$ by functoriality of `rationalPointMap`. The formula `modelTateAction_pow`
follows by induction from composition of the point actions.

Suppose $S$ is the spectrum of a finite field and $D$ is the spectrum of an
algebraic extension. The theorem `exists_finiteField_modelTateAction_pair`
treats two composable homomorphisms of commutative group schemes over $D$,
given models of all three groups over $S$. For each arrow assume that its
source model is quasi-compact and quasi-separated and that its target model
is locally of finite presentation over $S$. Both rational Tate maps
intertwine the actions for every $\sigma$ over one common finite intermediate
field. Indeed, the projections define pullback squares, so
`exists_finiteField_pointNaturality_pair` applies. Its conclusion identifies
the projections of the two sections obtained by acting before or after a
homomorphism. The point equivalence is injective, so these sections agree.
The rational Tate map of postcomposition is the ordinary induced Tate map,
which gives the two asserted identities.
