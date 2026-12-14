# Unitary points of a centralizer algebra

Let $σ$ be an algebra involution over a commutative ring $k$, let $g$
be the unit of a similitude, and write $B$ for its centralizer algebra
with the restricted involution. For a flat commutative $k$-algebra $R$,
`unitaryCentralizerPointsEquiv` identifies the unitary elements of
$R\otimes_k B$ with the intersection of the unitary group of
$R\otimes_k A$ and the centralizer of $1\otimes g$ in its unit group.

The proof uses the centralizer algebra and its inclusion from
`SimilitudeCentralizerPoints`. The inclusion after scalar extension is
injective and intertwines the two involutions. It therefore preserves and
reflects the unitary equation. Restrict `baseChangeElementCentralizerUnits`
using that equivalence of equations. The underlying map is the inclusion
on units, which commutes with coefficient maps by induction on tensors.

`commute_of_diagonal_centralizer` also shows that if $B$ is commutative,
any two elements of the ambient algebra commuting with $1\otimes g$
commute with each other. Indeed `baseChangeElementCentralizer` identifies
their commutant with the commutative tensor product $R\otimes_k B$.
