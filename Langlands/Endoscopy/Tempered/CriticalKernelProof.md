# The fixed points of a regular sign action

`criticalKernel` reads the infinite place at each archimedean index. The enumeration is injective and covers all places except the distinguished finite one. The two remaining types of indices contribute only finite places. This proves that the archimedean assignment is a bijection, and its graph determines it uniquely.

`CriticalDegree.lifts` supplies a tested place for the chosen lift and the stronger conclusion on the whole testing set for Mok. The proof pulls these conclusions back along the bijection.

A sign action with zero fixed subspace must reflect every doubled coordinate. Indeed the vector taking value zero on reflected coordinates and one elsewhere is fixed. Thus at a fixed point of the torus action, every complex coordinate equals its inverse and has value \(1\) or \(-1\). There are finitely many such sign vectors, so the union of their finite coordinate fibres is finite.

Finally a representative in the kernel of the packet map goes to the tested kernel by commutativity. Regularity of its sign action would give the finite torus fixed set just proved, contradicting the kernel test.
