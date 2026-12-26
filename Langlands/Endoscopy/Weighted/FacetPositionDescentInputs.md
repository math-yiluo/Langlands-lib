# Inputs for the rational descent of a position in a geometric subsystem

This file states two results, `FacetSubgroupCarryStatement` and
`FacetTameRepresentativeStatement`, and the implication
`FacetPositionDescentReductionStatement`, which derives
`FacetPositionDescentStatement` (module `Langlands.Endoscopy.Weighted.FacetPositionDescent`)
from them. It proves none of the three. All three are in namespace
`Langlands.Endoscopy.Weighted.Facet` and have the universe parameters `i x y r u` of
`FacetPositionDescentStatement`.

## The subgroup carry

`FacetSubgroupCarryStatement` has exactly the data and hypotheses of
`FacetPositionDescentStatement`, in the same order. Let $p$ be the residue
characteristic `ringChar k`. The statement assumes `WaldspurgerGood N p` and that the
character lattice $X$ of the based datum has rank at most $N$. Here $C$ is a chart
normalized by word vectors $W$ and realizing a transport $t$. The chart
$A = C.\mathrm{rechart}(g)$ comes from a geometric point $g$ of the chart group fixed
by the automorphisms of the separable closure that fix the generated tame field, and
$A$ realizes a transport $s$. Through $h : S\subseteq R$ and $i : M.G\to C.G$, $A$
restricts to a chart $M$ (`Chart.Restricts`) with a maximal apartment
(`Chart.MaxApartment`). The position $v$ is $t$-admissible at depth $r$
(`Transport.Admissible`), and $n$ is a rational point of $C.G$, taken to geometric
points through `Lie.affineMap` and `AffineWeil.sectionsCoeffEquiv`. Suppose some
geometric point $a$ of $M.G$ satisfies

$$
 \operatorname{Ad}(i(a)n)X\in\mathfrak g_{A,v,d}
 \quad\Longleftrightarrow\quad X\in\mathfrak g_{C,v,d}
$$

for every rational depth $d$ and geometric Lie vector $X$, where
$X\in\mathfrak g_{C,v,d}$ means `C.splitBound v d X`. The conclusion is that there
are a position $w$ and a **rational** point $m$ of $M.G$ such that $i(m)n$ carries $v$
in $C$ to $w$ in $A$ in the sense of `Chart.CarriesTo`: the valuations of the
rational characters at $g$, corrected by the heights of $i(m)n$, are the
displacements $(w-v)(\chi|)$ of the restricted characters, and
$\operatorname{Ad}(i(m)n)$ carries the bounds of $C$ at $v$ to those of $A$ at $w$.

This is the conclusion of `FacetPositionDescentStatement` without its conjunct
`s.Admissible w r`, which says that $w$ is an $s$-position, that all values of $w$
have denominators prime to $p$, and that the denominator of $r$ is prime to $p$. So
`FacetPositionDescentStatement` implies `FacetSubgroupCarryStatement`. What the
statement keeps is the Bruhat–Tits part of the descent used in Waldspurger,
*Endoscopie et changement de caractéristique* (preprint), §5.2, pp. 49–50, and
*Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*,
§6.9, pp. 1805–1806. In the preprint, when a rational element of the ambient group
moves $v$ to the image of a point $v'$ of the building of the subgroup, Lemme 5.1
shows that $v'$ is the image under a rational element of the subgroup of one of
finitely many fixed representatives (the set $V'_v$). On p. 1806 of the second
paper, elements $n_{v',v}$ of the reduced normalizer move $v$ to the images of
these representatives. In the charts: the geometric translate by $a$ puts the moved
position in the image of the building of $M$; rationality then allows a rational
translate by the subgroup to move it into the apartment of the chosen torus, at a
position $w$ of the changed chart.

## The tame representative

`FacetTameRepresentativeStatement` assumes `WaldspurgerGood N p` and that $X$ has
rank at most $N$. It concerns a chart $C$ with root set $R$ and a position $w$ with
rational values on $X$. Suppose the values of $w$ on the roots $\alpha_a$ (`D.datum.root a`,
$a\in R$) and on the restrictions $\chi| =$ `LeviHeight.restrict C.p C.L χ` of all
rational characters $\chi$ of the chart group have denominators prime to $p$. Then
some position $u$ all of whose values have denominators prime to $p$
(`TamePoint p u`) has the same values as $w$ on all these roots and restricted
characters.

This is a statement about lattices. Let $\Lambda\subseteq X$ be the sublattice
spanned by the roots $\alpha_a$, $a\in R$, and the restricted rational characters,
and $\mathbb Z_{(p)}$ the rationals with denominators prime to $p$. The hypotheses
say that $w$ takes values in $\mathbb Z_{(p)}$ on $\Lambda$. Suppose $X/\Lambda$ has
no $p$-torsion. The saturation $\Lambda^{\mathrm{sat}}$ of $\Lambda$ in $X$ is then
an extension of $\Lambda$ by a finite group of order prime to $p$, so $w$ takes values
in $\mathbb Z_{(p)}$ on $\Lambda^{\mathrm{sat}}$. That saturation is a direct summand
of $X$, and $u$ is $w$ on it and $0$ on a complement.

The absence of $p$-torsion is where the prime bound enters. In a chart, `C.L.weight`
identifies $X$ with the character lattice $X(T)$ of the torus $T$ of the pinning, and
`C.L.index` identifies $R$ with the roots $\Phi$ of the chart group $G$ relative to
$T$. The rational characters of $G$ form a saturated subgroup of the characters of
$G$, since they are its Galois invariants. The characters of $G$ form a saturated
subgroup of $X(T)$, and none of them except $0$ lies in the root lattice. Hence the
$p$-torsion of $X/\Lambda$ injects into the finite quotient of $X(T)$ by the span of
the roots and of all characters of $G$. That quotient is the character group of the
maximal torus of the derived group modulo the root lattice, and its order divides
the connection index of $\Phi$. The prime factors of the connection index of a root
system of rank $n$ are at most $n+1$, and the rank of $\Phi$ is at most $N$. The
prime bound `WaldspurgerGood N p` gives $p\ge N+2$, so $p$ divides none of these
indices.

## The reduction

`FacetPositionDescentReductionStatement` is the implication

$$
\texttt{FacetSubgroupCarryStatement} \to \texttt{FacetTameRepresentativeStatement}
\to \texttt{FacetPositionDescentStatement},
$$

at the same universe levels. The module
`Langlands.Endoscopy.Weighted.FacetPositionDescentReduction` proves it
(`facetPositionDescentReduction`). The admissibility of the descended position is
the part of the descent that is elementary in the split coordinates. The root values
and restricted character values of the position $w$ given by the subgroup carry are
tame, by a depth computation over the tame field and by the height condition. By the
tame representative they are those of a tame position, and the Galois stability of
the bounds at that position comes from that of the bounds of $C$ at $v$.
