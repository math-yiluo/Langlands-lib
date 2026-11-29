# The centralizer of a quintic norm-one torus in rank eight

Let `L/F` be Galois of degree five and let an anisotropic simply connected group `G` over `F` become split of rank eight over `L`. Write `N` for the norm-one torus of `L/F`. An actual closed inclusion `N ⟶ G` gives a connected reductive centralizer with anisotropic simply connected derived group `D`. Both are split over `L`, and `D` has split rank at most four over `L`.

Over `L`, the embedding decomposition realizes the norm-one torus as a split torus with four coordinates. A split maximal torus of the ambient group containing it also gives a split maximal torus of the centralizer. The bound `4 + rank D ≤ 8` is the dimension inequality for the central torus and the maximal torus of the actual derived subgroup. Split maximal torus conjugacy identifies the Lie dimensions with the split ranks.

`QuinticNormOneCentralizerStatement` assumes the given inclusion and a second closed inclusion of `N` in every nontrivial anisotropic simply connected group split over `L` of rank at most four. The second torus is maximal by its rank. If the derived group is trivial on all tests, its identity torus is maximal. Extending the resulting maximal derived torus along the central product preserves splitness over `L` and gives an ambient maximal torus. Its inclusion in `G` gives anisotropy.

`QuinticFiniteNormOneCentralizerStatement` also allows finite homomorphisms from the two norm-one tori. Each actual schematic image is a closed torus and the projection onto it is an isogeny. After extension to `L`, the image is a surjective image of a split torus and its Lie dimension is still four. This form applies when a norm-one torus maps through a simply connected cover.

This is the successive centralizer argument in Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, p. 394. The norm-one maps in the statements are the inputs obtained from the inner type `A₄` factors in that argument.
