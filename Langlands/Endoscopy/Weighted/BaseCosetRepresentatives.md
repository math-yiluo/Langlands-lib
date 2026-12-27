# Counting integral representatives on a model of the Levi

For $t:\Lambda\to G$, a subgroup $K$ and a subset $s\subset G$,
`CosetRepresentatives t K s x` says that $x:I\to G$ takes values in
$s$, every element of $s$ has the form $t(l)x_i k$ for some $k\in K$,
and any relation $x_j=t(l)x_i k$ implies $i=j$. Thus the indices list
exactly the double cosets meeting $s$. Neither uniqueness of $l,k$ nor
finiteness of $I$ is assumed. `CosetRepresentatives.map` transports
these conditions by a group isomorphism preserving the data.

For a Lie sum row let $H$ be the stabilizer at class $c$, $T$ its largest
compact subgroup and $K$ a compact open subgroup of the acting group.
Suppose the Arthur weight at $c$ is identically one, the weighted unit
function is right $K$-invariant and $L$ is a translation lattice
complementary to $T$ in $H$. In `LieSumData.cosetCount_eq_card`, take
$t=L.\mathrm{trans}$ and $s=\{g:g^{-1}X_c\in U\}$ with the given Lie
action and lattice test $U$. Then the double coset count with relative
stabilizer indices equals $\# I$ in $\mathbb R_{\ge 0}\cup\{\infty\}$.
Indeed `TranslationLattice.tsum_weight` expands the stabilizer indices
by counting modulo translations. The map from $I$ to this quotient is
injective, covers the support, and the weight there is one. Summing the
constant one gives the extended cardinality.

`LocalLieFamily.baseCosetCount_eq_card` applies this formula to a
normalized local family with a closed integral Levi model $N$ inside
the ambient model. Choose a `StabilizerTorus` for the rational endpoint
$X_c$ in the Levi. Its `translations` are obtained by lifting the image
of the orders of rational characters with `TorusOrders.representative`
and including the torus in the Levi. Here $K=N(\mathcal O)$ and the
test is $g^{-1}\cdot X_c\in\operatorname{Lie}(N)(\mathcal O)$.
The base cell Levi and the given Levi represent the same centralizer.
The resulting isomorphism identifies units and Lie lattice tests by
closedness, and carries the indicated translations to the ones obtained
from `TorusOrders.baseLattice` in the cell stabilizer. The cell weight
is one by `chartWeight_one` and right invariance follows from lattice
stability. This proves the count for any such system of representatives.

This is a derived step for the unweighted terms of Halleck-Dubé,
arXiv:2611.26750v1, §16.1 and Lemmas 16.20–16.21 (pp. 158–160).
It leaves the enumeration of the integral translates to a separate
geometric calculation.
