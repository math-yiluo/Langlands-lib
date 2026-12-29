# The apartment input for carrying a position

These are internal statements obtained by separating two clauses of
`Chart.CarriesTo` in `FacetSubgroupCarryStatement` from
`Langlands.Endoscopy.Weighted.FacetPositionDescentInputs`.

`FacetSubgroupApartmentStatement` keeps all the hypotheses of that proposition.
Assume the prime and rank bounds, a normalized chart $C$ realizing $t$, and
a geometric point $g$ fixed over the tame field such that $C' = C.\mathrm{rechart}(g)$
realizes $s$. Suppose $C'$ restricts to the chart $M$ along $i$ for $S \subseteq R$,
and $M$ satisfies `MaxApartment`. Let $v$ be admissible for $t$ at $r$ and let
$n$ be rational in the ambient group. Suppose a geometric subgroup element $a$
makes $\operatorname{Ad}(i(a)n)$ identify the bounds at $v$ in $C$ with those
at $v$ in $C'$.

The conclusion asks for a rational position vector $w$ and a rational
subgroup element $m$ such that, at every rational depth $d$ and for each
absolute Lie vector $X$,
$$
C'.\mathrm{splitBound}(w,d,\operatorname{Ad}(i(m)n)X)
\quad\Longleftrightarrow\quad C.\mathrm{splitBound}(v,d,X).
$$
This expresses the apartment conclusion in terms of filtrations alone.
It imposes no height equations, tameness or Galois stability on $w$.

`FacetSubgroupCarryReductionStatement` asserts that this input implies
`FacetSubgroupCarryStatement`, which also requires the character height
equations. The reason for separating these clauses is that the bounds depend
only on the values on roots, as expressed by `Chart.splitBound_eq_iff`.
One can therefore seek to correct the heights by adding a functional
vanishing on those roots. This file states the implication.
