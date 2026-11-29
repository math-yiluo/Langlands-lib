# Maps into a finite product of inequivalent irreducibles

`MultiplicityFreeProductMapStatement` takes a complex representation of a monoid
and a finite family of pairwise inequivalent irreducible complex representations
of that monoid. It takes a nonzero intertwiner from the source to each family
member and states that their product map is surjective. If the source has
composition length at most the size of the family, the same map is bijective.

This is the algebraic step in Waldspurger V.1.1, printed pp. 289–290, where
the component maps \(\alpha_s\) are assembled to identify the unitary Jacquet
module with the product of irreducible inductions. The formulation uses the
composition length over the complex monoid algebra and permits the source,
indices, and family carriers to lie in separate universes.

`multiplicityFreeProductMap` reads the coordinate intertwiners as monoid algebra
linear maps. Each is surjective by irreducibility. Their product target is
semisimple, so the image has a complement. Schur's lemma makes the projection
onto the complement diagonal. It vanishes on the image, and coordinate
surjectivity then makes every diagonal block zero. The kernel of the surjection
has length zero under the length bound, by additivity in the kernel sequence and
the length-one formula for each factor.
