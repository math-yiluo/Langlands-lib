# Geometric points modulo the centre

`Langlands.GroupScheme.IsSimplyConnectedDerivedCover.exists_central_mul_lift`
is the geometric group calculation used to lift conjugations in
`DiagramLieCoverStatement`. Let $i : D \to G$ be the derived subgroup of a
connected reductive group over $F$, and $p : A \to D$ its simply connected
cover. Over any algebraically closed extension $K/F$, each $g \in G(K)$
can be written $c\,i(p(a))$ with $a \in A(K)$ and $c$ central in the sense
of the centre subfunctor. In particular $c$ remains central on extension to
dual numbers, as needed for the adjoint action.

The proof uses `reductiveCentralTorusSurjectivity` for the given inclusion
$i$. This gives a central torus $Z$ and a surjective multiplication map
$Z \times_F D \to G$. The source is locally of finite type over $F$ by
base change and composition, using smoothness of the semisimple group $D$.
The private lemma `lift_geometric_point` applies
`exists_rationalPoint_lift_of_mem_range` to the underlying scheme morphism,
which is locally of finite type because its source is locally of finite type
over $F$. The lift respects the structure maps because its composite is the
original point. Applying this lemma to multiplication gives a point of the
product above $g$. Applying it again to the surjective central isogeny $p$,
whose source is also smooth, lifts the second projection to $a$. The image
of the first projection is central by the choice of $Z$. Expanding
`subgroupProductMap` gives the asserted equality of points.
