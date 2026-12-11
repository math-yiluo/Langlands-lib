# Hilbert realization of an irreducible Harish-Chandra submodule

`irreducibleHarishChandraSubmoduleRealization` starts with an injective
Harish-Chandra intertwiner into an admissible unitary Hilbert representation.
It realizes the source as the canonical Harish-Chandra module of an
irreducible unitary representation that embeds isometrically and equivariantly
in the ambient representation.

The proof uses `topologicalClosure_map_invariant` to take the invariant norm
closure of the image. Its inclusion and the
orthogonal projection onto it intertwine the group actions, so each restricts
to the canonical Harish-Chandra modules. The projection is the identity on the
image after inclusion. Conversely, an included Harish-Chandra vector is
compact-finite and belongs to the norm closure of the image, so
`topologicalClosure_map_comap_eq` puts this vector in the image. Thus projection
after the original intertwiner gives a bijective Harish-Chandra intertwiner
with the closure's module. Irreducibility transfers along the equivalence and
then gives Hilbert irreducibility.

The closure recovery and the equivalence of Hilbert and Harish-Chandra
irreducibility are the arguments of Knapp, *Representation Theory of
Semisimple Groups* (1986), Theorem 8.9 and Corollary 8.10, printed p. 212.
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
of Reductive Groups*, second edition (2000), IV.3.5, printed p. 83, uses such
a realization of a submodule of imaginary-parameter induction.
