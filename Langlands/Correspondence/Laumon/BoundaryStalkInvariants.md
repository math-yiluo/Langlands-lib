# The invariant image of specialization

The specialization map identifies the direct-image stalk with the
inertia-invariant subspace of the generic stalk. This is the stalk
description associated with the local monodromy in Laumon (1987),
(2.2.1), pp. 155–156.

The proof factors specialization through sections over the inertia fixed
field and then over the separable closure. The closed-stalk comparison
and `isIso_boundaryInertiaSectionsMap` identify the source with the
sections over the fixed field. On the other side,
`boundaryInertiaStalkIso` identifies sections over the separable closure
with the generic stalk, using the scalar tower and the generic-stalk
comparison.

Lisse descent makes restriction to the separable closure injective.
Its image consists of sections fixed by the automorphisms over the
inertia fixed field. The fixed-field theorem identifies these
automorphisms with the inertia subgroup by restriction of scalars.
Naturality of the separable-closure and generic-stalk comparisons
identifies their action on sections with generic monodromy. Composing
the two isomorphisms with the descent map gives the injectivity and
image assertions for `boundaryStalkRestriction`.
