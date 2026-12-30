# Recovering a whole cell from its outer columns and row contents

In the Jacquet filtration comparison of AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, §4.3, pp. 84–86, consider two
whole cells with row assignments $x,y$. Write $\sigma$ for the involution on
columns and $\rho$ for the list of their cuspidal labels. The auxiliary
argument here separates two kinds of information about the pair of cells.

`RowAssignment.content` counts labels with multiplicities. Assume the outer
pairs are aligned and the content of row $k$ in $x$ equals that of the
reflected row in $y$ with labels $\rho\circ\sigma$. Reindex the second sum
by $\sigma$. The entire contribution of the paired columns now agrees, so
it cancels in the multiset equality. A fixed column is determined by its
label among the remaining columns. Taking $k$ to be its row in $x$ forces
its row in $y$ to equal the reflection of $k$. Thus `Aligned.reflects` only
needs distinctness among the fixed columns. In `Aligned.partner_of_content`,
the transport criterion for whole cells identifies $y$ with the partner of
$x$ in the support order.

`Columns.exchange_of_coarse` combines this argument with two hypotheses.
`HasCoarseKernel` supplies a symmetric parabolic isolating the paired
columns and the kernel condition on sections over its identity coset.
`RowComparison` states the implication from failure of vanishing overlap
to equality of the row contents. If the projected orbits are disjoint after
twisting, the cutoff gives vanishing overlap. Otherwise the paired columns
align, and the multiset argument forces partnership whenever vanishing
overlap fails. The support exchange follows from `exchange_of_overlap`.
