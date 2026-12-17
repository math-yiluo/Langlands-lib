# Maps to coarse algebraic spaces

For a stack in groupoids `F`, `isoClasses F` is the presheaf sending a test
scheme to the isomorphism classes of its objects. Mathlib's
`isomorphismClasses` takes care of the quotient in each category. The unit
and composition isomorphisms of the pseudofunctor give the presheaf laws.
Likewise a strong transformation induces `isoClassesMap` by applying its
components. Its comparison isomorphisms give naturality on classes.

An algebraic space takes values in sets, so a map to it assigns a section
to each class of objects, naturally in the test scheme. `IsCoarseSpace p`
requires such a map `p` to induce a bijection from isomorphism classes to
sections over every algebraically closed field over the base. It also
requires that composition with `p` give a bijection between maps out of the
algebraic space and maps out of `isoClasses F` to any algebraic space over
the same base. The universal property is imposed on the presheaf of classes
itself, with no assumption that this presheaf satisfies descent.

`CoarseSpace F` packages a choice of space and map with both properties.
`desc` uses surjectivity in the universal property to factor maps, and
`hom_ext` uses injectivity to establish equality. Applying this to the
composite of `isoClassesMap` with a coarse map gives `CoarseSpace.map`.
The factorization identities and uniqueness prove the identity and
composition laws and the canonical `uniqueIso` between two choices for
one stack. This is a construction for given coarse spaces and makes no
existence assertion.
