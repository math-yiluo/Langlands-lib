# Diagonal Weil representations in the local Aubert construction

The sign in the co-tempered packet calculation of AGIKMS, §§5.1 and 5.4, uses the infinitesimal character of the parameter. This module constructs `InfinitesimalData` and `PacketTable.AubertRow` from Weil representations. It uses two different involutions on irreducible constituents. The packet of the exchanged parameter is supplied by `PacketTable.Swap` throughout.

## Ordinary duality

For a table with extension `none`, `ordinaryBlock` reads the matrix parameter at an odd special orthogonal, symplectic or even orthogonal index. `OrdinaryBlocks` asks for representatives agreeing in class with these matrices at every index. The pullback to the Weil group takes values in the fixed points of the involution on the character domain. Admissible characters pull back continuously, and a self-dual twist of a block is required to realize the corresponding twist on the diagonal Weil representation.

`OrdinaryBlocks.data` takes the constituents of that representation with multiplicities. Dualizing a twist by $\chi$ twists the dual by $w\mapsto\chi(w^{-1})$. The proof evaluates both actions on a linear form and passes to the irreducible basis. For the self-dual characters above this is the original pullback. This gives the permutation of classes required for the sign comparison across twists.

A `Tensor` supplies the tensor formula for a representative of a good block and an irreducible self-dual diagonal Weil representation for its first factor. For Arthur dimension $d$, position $j$ corresponds to twisting that irreducible by the half-norm character to the power $d-1-2j$. The exponent at $d-1-j$ is the negative of this one. Duality therefore reverses the string. The diagonal tensor formula in `Parameter.ArthurWeights` and irreducibility identify its multiset with the constituents of the original block.

For a block in the paired part, `OrdinaryBlocks.row` assumes an equivalence of its partner's diagonal matrix representation with the dual. Injectivity of realization in the exact Grothendieck group identifies the coefficient vectors under duality. Taking counts gives the required equality of multisets. These data together supply all the block conditions of an Aubert row.

## Conjugate duality

`InfinitesimalData.ofQuadratic` uses the conjugate duality attached to a quadratic Weil lift. The twist comparison follows from the pullback in `ECR.WeilCatalog`. `AubertRow.ofQuadratic` takes its strings and paired constituents from `ECR.WeilDecomposition`. The comparison of this catalog with the table's matrix representatives is external to this construction.

`AubertRow.star_of_derivatives` applies `ECR.DerivativeFamily.star` at each occurrence of the exchanged packet with the very same sign function. Membership of these occurrences in the derivative family is a hypothesis. The construction leaves the virtual character and transfer identities open.
