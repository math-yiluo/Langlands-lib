# A parameter for flat closed subschemes over a general base

`exists_parameter` gives a `FiniteFlatSubschemeParameter.Parameter` for
every finite flat locally finitely presented scheme $X$ over any scheme
$S$. In particular the separated, locally finitely presented parameter
has a universal ideal on its fibre product with $X$. For every $T\to S$,
each ideal on $X_T$ cutting out a flat locally finitely presented closed
family is obtained by a unique map of $S$-schemes to this parameter.

The proof derives the assertion from `finiteFlatSubschemeParameter` on an
affine open cover of $S$. For $T\to B\to S$, the canonical isomorphism
$(X_B)_T\cong X_T$ identifies the two sets of ideals by extension along
the isomorphism and its inverse. Both projections to $T$ agree under this
identification. Commutativity with a further change of test gives the
natural isomorphism `subschemeBaseChangeIso`.

A parameter on any base gives a representation of `subschemeFunctor` by
pulling back the universal ideal, using the classifying property for
bijectivity. Conversely, the identity point of a representation gives
the universal ideal. Naturality identifies evaluation on every point
with pullback of that ideal.

By `subschemeFunctor_isSheaf`, these local representations are of a
single Zariski sheaf. Lifting values to the universe used by
`AlgebraicSpace.LocalRepresentation.exists_representation_zariski`
gives a global representative. Separatedness and local finite
presentation descend from the charts by
`AlgebraicSpace.LocalRepresentation.property_of_local_representations`.
Full faithfulness of the universe lift recovers the representation in
the original universe and hence the universal family.
