# Central signs under refinement of parabolics

`LatticeAction` records the scalar action of every integral cocharacter
of the split center evaluated at $-1$. A homomorphism from the ambient
lattice to the multiplicative group of complex numbers supplies the scalars.
The block tests imply this action by `BlockAction.split` for a faithful
frame, provided the scalars agree on each nonzero block. Conversely one
can test the lattice action on the block cocharacters.

`LatticeAction.descend` gives an internal way to verify the signs of a
representation realized by a principal graph in an inner induction. It
assumes inclusion of the outer split lattice in the refined lattice, a
splitting frame respecting each of these lattices, and the split Lie
matrices for the outer pair. The frames may have different coefficient
fields. Commutation with the split Lie diagonal implies commutation with
the corresponding sign matrix, since equal exponents have equal powers
of $-1$. This both transports the sign between frames and proves that
the sign in the inner inducing group is central in the outer zero Levi.

For a central element, left translation on smooth sections moves to the
right. The inverse in translation cancels the inverse in covariance, so
the scalar on the coefficient is also the scalar on the induced Hilbert
space by density. Subtracting a scalar multiple of a pair in the graph
from its translate gives a pair with second coordinate zero. Injectivity
of the projection implies the scalar identity on the domain, which
contains the dense Harish-Chandra space. This argument uses no bounded
intertwiner extending the graph.
