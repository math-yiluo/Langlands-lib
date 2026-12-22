# Relative frames of pairs with a regular reference

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15, p. 84,
uses the Kostant pair on the open where the characteristic is regular
semisimple. A comparison of pairs there must allow the reference bundle
itself to be nontrivial. The construction here works with any quotient
objects $P,Q$ for a group scheme $G$ acting on $Z$ over a scheme $S$.

`DiscProduct.frameSubfunctor` cuts out field-preserving families among
$G$-equivariant maps of the underlying torsors. Its sections over $T$ act
on points over all schemes mapping to $T$. The field condition is local
by separatedness of the represented sheaf of $Z$, giving `frame_isSheaf`.
`Frame.bijective` uses simple transitivity to get injectivity. A preimage
of a point exists after pullback to the reference torsor. Injectivity
forces compatibility, so effective epimorphism descent gives the preimage
on the original test.

`RegularAction P H` assumes an action of $H$ on the bundle of $P$ commuting
with $G$, preserving its field, and simply transitive between points with
the same field on every test. This action gives a left action on frames
by precomposition with inverse translation. For any two frames, evaluate
after adjoining a point of the reference torsor. The unique translation
relating the values is independent of that point by equivariance and
commutation. Descent gives simple transitivity on the frame sheaf.

`LocallyRelated P Q` asks for a point of each bundle with equal fields
after an fppf cover. `Frame.ofPoints` extends the prescribed image of that
point by equivariance. Pulling back this construction provides local
sections for `RegularAction.frameTorsor`, a torsor in fppf sheaves. The
regular action and local relatedness are hypotheses on the pairs.
