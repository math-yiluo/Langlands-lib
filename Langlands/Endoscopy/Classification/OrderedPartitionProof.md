# Summing the contributing classes on an ordered cut

`PacketTable.Transfers.orderedPartition` proves
[OrderedPartitionStatement](OrderedPartition.md). It converts `ClassDescent`
into [WeightDescent](OrderedWeights.md) at the same cut, assuming
[LeviBifactorStatement](../SimultaneousTransfer/LeviBifactor.md).

## The sum over active indices

For a list $X$ with coefficients $a_i$ and columns $v_i$, write
$V(X)=\sum_i a_i v_i$. For a measured row, $a_i$ is the term weight
divided by the orbit's discriminant multiplier. The column is the unit
vector at the image of the orbit symbol in the quotient by `Cut.incidence`,
minus the unit vector at the class of the zero symbol. `Quot.sound`
identifies an inactive symbol with the zero symbol, so its column
vanishes. It also identifies each active Levi symbol with any ambient
symbol related by `Descent.Corresponds`, so the two columns agree.

`ClassList.active` splits off the vanishing terms. Suppose $e$ maps the
disjoint union of the active indices of lists $Y_t$ bijectively onto the
active indices of $X$. If matched columns agree and
$a_{e(t,j)}=s_t a_{t,j}$, then `ClassList.partition` reindexes the active
sum by $e$ and distributes the scalar action to obtain
$$
V(X)=\sum_t s_t V(Y_t).
$$
This counts repeated occurrences separately. Empty pieces contribute zero.

## Source normalization

Fix an active index $j$ of $Y_t$. Its existence lets `ClassList.Factors.scale`
choose the base index $i$ supplied for this piece. For the ambient and
Levi factors $\Delta$ and $\eta$, the unit
$u=\Delta(e(t,i))/\eta(i)$ has complex value $s_t$ by the base equality
and nonvanishing of $\eta(i)$. The root and pairing restrictions hold
on the graph of $k\mapsto e(t,k)$. Applying the normalized comparison in
`LeviBifactorStatement` to this graph with scalar $u^{-1}$ gives
$\eta(j)=u^{-1}\Delta(e(t,j))$. Multiplying by $u$ recovers the required
ambient coefficient $s_t\eta(j)$.

At power $n$ and group row $\delta$, the pieces are indexed by
$t=(z,\gamma)$ with $\gamma\in\operatorname{supp}(c_{z,n,\delta})$.
The scale is $s_t=\chi_z^n c_{z,n,\delta}(\gamma)$. Summing first over
$\gamma$ lets the proof factor $\chi_z^n$ out of that sum.

## Ordered product normalization

`ClassList.product` expands the tensor of two vectors as the sum on the
product list, with coefficients $a_i^+a_j^-$ and columns
$v_i^+\otimes v_j^-$. A tensor vanishes if either index is inactive.
For fixed $z$, `TargetPartition` supplies a single bijection on active
pairs. Both columns agree with their Levi counterparts, and the ambient
product coefficient is $c_{z,n,\delta}(\gamma)$ times the Levi product
coefficient. Thus the same partition argument uses this scalar once,
with no division by either coefficient.

On both sides `orderedPartition` rewrites sums over support subtypes as
`Finsupp.sum`. It keeps the same presentations, central elements, units,
coefficient family, levels, component and compactness conditions, and
applies the two computations at the powers where `ClassDescent` gives
strictness and the partitions for all rows.
