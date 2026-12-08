# Adelic root and diagonal elements at one infinite place

The model of an infinite place identifies its completion with \(\mathbb R\)
or \(\mathbb C\). `rootAdele` inserts an additive parameter in that
completion and fills the remaining components with zero. `unitIdele`
inserts a unit there and fills the remaining components with one. Both
insertions are continuous by continuity of the completion coordinates and
the product topology.

The single-place matrix inclusion sends a transvection with parameter
\(x\) to the adelic transvection with parameter `rootAdele x`. It sends a
diagonal matrix to the adelic diagonal matrix formed by applying
`unitIdele` to its diagonal units. The proofs compare the finite matrix
and each infinite completion matrix. They use the entrywise definitions
of a transvection and a diagonal matrix.
