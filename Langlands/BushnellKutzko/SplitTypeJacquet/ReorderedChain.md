# Reordering the jumps of a lattice chain

An adapted basis splits a lattice chain over the valuation ring of a
nonarchimedean local field into coordinate blocks, one for each jump in a
period. Given a permutation `σ` of the layer indices, `reorderedChain`
uses the coordinates of block `σ i` for the jump from `i` to `i+1`.
Each block has positive rank because successive lattices are distinct.

The reordered chain has the original period. In the first period its
lattices impose integrality of all coordinates and vanishing of residues
in the blocks that have already jumped. This identifies the lattice at
zero in both chains and, by periodicity, at every integer multiple of the
period. The residue coordinates in the block at each jump give
`reorderedLayerBasis`.

The construction uses the split-coordinate description in Bushnell and
Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
§1.1, printed pp. 20–23. Permuting the jumps at a common initial lattice
implements the reordered relative layer ranks used in (8.3.4), printed
pp. 291–292.
