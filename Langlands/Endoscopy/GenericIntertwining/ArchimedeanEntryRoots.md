# Restricted roots from nonzero matrix entries

`ArchimedeanClassical.HasEntry R i j` means that some element of the real
Lie algebra of the matrix group has nonzero $(i,j)$ entry. The coefficient
field is `RCLike`, so the coordinate is an $\mathbb R$-linear map with
values in the coefficient field.

`HasEntry.weight` finds a nontrivial weight space for the split part of
any given parabolic pair. Indeed, if the coordinate vanished on every
weight space, the kernel would contain their supremum, which equals the
Lie algebra by `ParabolicPair.iSup_rootSpace_eq_lieAlgebra`. On a weight
vector with nonzero entry, evaluating the commutator with a diagonal
split element $A$ gives
$$
 (A_{ii}-A_{jj}) X_{ij}=\gamma(A) X_{ij}.
$$
Cancellation determines the value of the weight on every such $A$.
This argument includes the zero weight.

`ReadsRoots.of_entries` applies this observation to the diagonal values
of a map $H$ on the integral split centre of a Levi $L$. For each positive
coroot $\alpha$ with nonzero restriction, assume one occurring entry and
one $r>0$ give the diagonal difference $r\langle\alpha,y\rangle$ at
$H(y)$ throughout that centre. The weight found for this entry cannot
be zero, since that would force the restriction to vanish on the centre,
and it already vanishes off the centre by definition. This proves the
root comparison used in `ArchimedeanWeightDirections`. These criteria
are derived from the weight decomposition and the matrix commutator.
