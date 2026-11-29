# The A₂ subgroup of a signed D₄ pinning

`GaloisPinningData.exists_quadraticSplit_typeA2_of_typeD4_signed` constructs an actual closed simply connected subgroup whose split pinning over a quadratic Galois extension has Cartan matrix A₂. The input is a simply connected group with a numbered absolute D₄ pinning on a maximal torus over the ground field. Each ordinary Galois action on the root datum equals its star action or the star action followed by simultaneous negation. A supplied quadratic field is used if the constructed subgroup is already split.

Reflect the base to make the two star-fixed roots a simple face. A scaled integral cocharacter is zero on that face and positive on the other simple roots of the reflected base. The full star action fixes all the zero roots by their span, and the ordinary Galois action preserves this set. The cocharacter centralizer descends. Its derived group is simply connected, and its actual based root datum is the zero face.

The roots of the derived group are the restrictions of the ambient zero roots to its maximal torus. Naturality of Galois character pullback gives their common sign for each absolute automorphism. Semisimple character rigidity extends that sign to the entire character lattice. The signed splitting lemma gives a split maximal torus over a quadratic field, and the comparison of split pinnings preserves the A₂ numbering.

The invariant-root construction comes from Platonov and Rapinchuk, *Algebraic Groups and Number Theory*, §6.6, Theorem 6.26, printed p. 354. [Chapter 6](https://www.sciencedirect.com/science/article/pii/S0079816908620711)
