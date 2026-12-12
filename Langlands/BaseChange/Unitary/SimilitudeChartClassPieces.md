# Scalar pieces of a chart orbit

Let $\nu:P\to A$ be a homomorphism to a commutative group and let $J=\nu^{-1}(C)$.
Write $\pi$ for the projection from $P$ to $\nu(P)/(\nu(P)\cap C)$.
It is surjective with kernel $J$. For a subgroup $T$ of $P$,
`chartOrbitalBaseProjection` sends $Tg$ to $\pi(T)\pi(g)$.
Two representatives have the same image precisely when $h=tgj$ for some
$t\in T$ and $j\in J$, by lifting the multiplier difference to $T$.
For the twisted centralizer of $x$ this is equivalent to chart conjugacy
of the two corresponding twisted conjugates of $x$.

`exists_isChartClassFamily` uses `ChartClassIndexing` to enumerate the finite
quotient of eligible multipliers by $D=\nu(T)(\nu(P)\cap C)$ and lift one
representative of each coset to $P$. For a level subgroup $K$, the piece
of a representative $g$ is the image of $gK$ in the scalar base. This image
is compact for compact $K$ and continuous $\nu$. If eligible level multipliers
belong to $D$, the pieces of distinct classes are disjoint. Indeed, an
overlap forces the two representative multipliers to differ by an element
of $D$ times a level multiplier which must itself be eligible. Conversely,
when $\nu(g)$ is an eligible multiplier times a level multiplier, removing
the latter gives a chart class. Restoring it puts the base point of $g$
in that class's piece.

For the extension chart at an associated regular pair,
`SimilitudeChartDatum.Bₑσ_inf_map_Kₑ_le` proves the needed level inclusion.
Factor an eligible multiplier into a fixed multiplier and a chart multiplier.
Descend the fixed factor modulo the chart constraint to a base level multiplier,
then use the base centralizer inclusion and the associated centralizer image
identity. This derives the piece description for the similitude group products
of Kottwitz (1986, §4, pp. 249–250) and Clozel (1990, §6.1, pp. 282–285).
