# The labelled test on the KP automorphic quotient

For the KP trace cover of rank $r+1$ with $r>0$ under Mezo's first
assumption, `traceTest` specializes `kpLabelTestOperator` to a finite set
$V$ of finite places. It uses the chosen archimedean lift, the twisted
finite inclusions and the subgroup given by the adelic lifted level with
identity coordinates on $V$. The quotient measure is finite and right
invariant. The test on the subspace for label $t$ first projects to the
outside level, then applies a smooth compact archimedean kernel and the
product of the selected Schwartz–Bruhat tests. It acts by zero on the
orthogonal complement of this subspace.

The finite orbit maps are continuous by identifying each coordinate
with the twisted adelic embedding. The outside level commutes with the
selected factors by disjoint support, and the infinite lift commutes with
the whole finite image. Hence `kpLabelTestOperator_range` gives genuine
discrete image vectors fixed by the outside level. If every finite place
outside $V$ is tame, `traceLocalEquiv_level` identifies the chosen local
splittings there with the lifted levels. Inserting a single such element
in the outside subgroup gives `traceTest_range` for the individual twisted
embeddings.

`traceLevelSmoothing` requires Hilbert–Schmidt smoothing by every smooth
compact archimedean kernel on the labelled subspace fixed by each joint
level. A joint level adjoins arbitrary compact open subgroups at the
selected places to the outside level. `traceTest_traceClass` deduces trace
class from this hypothesis by `kpLabelTestOperator_traceClass`, using the
local splitting topologies and commutation of distinct finite coordinates.
The Hilbert–Schmidt estimate is a hypothesis of this implication.
