# Successive quotients in block coordinates

In the first period of `LatticeChain.blockChain`, membership of a vector in the
lattice at step \(s\) requires integral coordinates throughout and coordinates
in the maximal ideal in each block whose jump is before \(s\).
`mem_blockChain_firstPeriod` obtains these conditions from the integer valuation
bound of `mem_blockChain`.

For a lattice chain with those coordinate conditions, `blockLayerEquiv` gives the
residue-field linear isomorphism from the layer at step \(i\) to the coordinate
space of the block that jumps there. Reducing the coordinates in that block is
surjective by lifting those residues and setting all other coordinates to zero.
Its kernel inside the lattice at \(i\) is the next lattice. `blockLayerBasis` is
the pullback of the coordinate basis. The coordinate equivalence may be taken
from any ambient vector space in which the stated lattice conditions hold.

These descriptions follow from the diagonal lattice-chain coordinates of
Bushnell and Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), §1.1, printed pp. 20–23.
