# Transport of compact highest-weight spaces

A Cartan projection `p` identifies weights of the semisimple summand with their pullbacks. In the action of the larger Cartan add a fixed scalar form `η`. The map of complex Lie algebras identifies each specified compact root space in the source with the root space of its pulled-back form. The equivalence of carriers intertwines the action of these Lie algebra elements.

`compactHighestWeightSpaceEquiv` restricts the carrier equivalence to the subspaces defined by the Cartan eigenvalue and compact root annihilation conditions. Surjectivity of `p` gives equivalence of the Cartan conditions. The root-space image identities let each root annihilation condition be checked in either carrier. This proves equality of the image of the source submodule with the target submodule.

`compactHighestWeights_transport` preserves the dimension of the distinguished submodule. For any nonzero highest-weight vector in the target, subtraction of `η` gives a Cartan eigenvalue through `p`. Evaluating on a section of `p` recovers the source weight. Its highest-weight vector is nonzero by the carrier equivalence. Pulling back the list supplied by the source bound gives a list of roots in the target and preserves its sum. `rho_image_comp_of_surjective` also preserves the half sums, by reindexing along the injective pullback on linear forms and applying linearity.

These are algebraic steps in the passage from a semisimple factor and scalar central torus to a connected group with compact centre. The product and restriction of the representation in this passage appear in Borel–Wallach (2000), proof of II.5.4, printed p. 41. The two multiplicity clauses being transported are those of II.5.2, printed p. 40.
