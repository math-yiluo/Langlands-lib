# Recovering a lattice chain from its hereditary order

`LatticeChain.shiftIndex L d` uses the lattice of `L` at `i + d` for its
lattice at `i`. Its periodicity follows from that of `L`.

`LatticeChain.exists_lattice_eq_of_order_stable` recovers each lattice
of a second chain that is preserved by the order of `L`. Place the
stable lattice between two consecutive lattices of `L`, using the
largest index at which containment holds. A coordinate projection in a
splitting basis gives a vector of the stable lattice at exactly this
index. A rank-one endomorphism maps that vector to any given vector of
the containing lattice. The lattice index formula for scalar multiples
shows that this endomorphism belongs to the order, so its image belongs
to the stable lattice.

Applying this characterization in both directions gives an increasing
bijection of the integer indices of chains with the same order. An
increasing bijection preserves successors, so it is a translation.
This proves `LatticeChain.exists_indexShift_of_order_eq`. These are
consequences of the lattice-chain and splitting-basis constructions
used for hereditary orders in Bushnell–Kutzko, *The admissible dual of
GL(N) via compact open subgroups* (1993), §1.1.
