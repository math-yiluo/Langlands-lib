# Positive mass under bounded parabolic motion

`parabolicMass` proves [ParabolicMassStatement](ParabolicMass.md). It
relates the [parabolic change of variables](ParabolicComparisonProof.md)
to the [measure estimate for products of adjacent ratios](MassProductProof.md)
in the setting of Mœglin–Waldspurger II.1.5 described in the statement.
The Jacobian, bounded translation of the whole Levi orbit, single-factor
limits and comparison identities are hypotheses.

## Coordinates and the joint measure

Write $x\in A\backslash M$, let $o_b(x)$ denote the Levi orbit map at
$p_b$, and let $o(x)$ denote the one at the fixed point $y$. For all
sufficiently late $b$ there is a $d\in D$, with $D\subseteq M$ fixed
and compact, such that $o_b(x)=d\,o(x)$ for every $x$. Denote the
compact subgroup by $K_0$ and the radical by $U$. In the coordinates
after the commutator substitution the ambient point is

$$
 P_b(x,n,k)=k^{-1}j(o_b(x))n k,\qquad n\in U,\quad k\in K_0.
$$

In `joint_of_ae`, `parabolicComparison` with the identity coordinate
map gives the joint measure of the ambient quotient variable $q$ and
$(x,n)$. It is the image under `pair` of the original product measure
scaled by $a_b$. The two marginals are $a_b\nu_H$ and
$\lambda=dk(K_0)(\nu_A\otimes du)$, respectively. The orbit point at
$q$ equals $P_b(x,n,k)$ on the original parameters, with $n$ given by
`change`. An almost everywhere implication on those parameters still
holds after scaling the measure. For a measurable event on the pair,
`ae_map_iff` then transfers the implication to the joint measure.
Measurability here follows from that of the sets and functions in the
comparison. In particular, orbit maps are continuous by descent along
the quotient projections, so inverse images of compact sets in the
Hausdorff ambient space are closed.

## From compact ambient support to a finite chart region

Fix compact $S\subseteq X$. By `ParabolicChart.mem_conjPreimage`, if
$P_b(x,n,k)\in S$ then $(o_b(x),n)$ lies in `conjPreimage S`. This
set is compact by `isCompact_conjPreimage`, using compact conjugation
and the closed embedding of the parabolic product. Write $R$ and $N$
for its projections. The set $L=\{d^{-1}r\mid d\in D,\ r\in R\}$ is
compact by continuity of inversion and the left action. Undoing the
translation gives $(x,n)\in o^{-1}(L)\times N$ eventually whenever
$P_b(x,n,k)\in S$.

`finite_region` proves measurability and finiteness of this fixed
rectangle. Its measure is $dk(K_0)\nu_A(o^{-1}(L))du(N)$, finite by
`locallyFinite` at $y$ and finiteness of Haar measure on compact sets.
`inChart` restricts the almost everywhere limit to this rectangle and
applies `joint_of_ae` to the containment together with `represents`.
This gives the first clause.

## From a reference region to positive mass

For the measure preserving $f$ in the second clause, $f^{-1}(K)$ has
finite positive $\lambda$-measure. `compact_subset` uses inner regularity
on sets of finite measure to choose a compact measurable
$E\subseteq f^{-1}(K)$ of positive measure. Here $A$ and $U$ are closed,
so the quotient and radical are locally compact, Hausdorff and second
countable. The compatible quotient measure is regular and the radical
measure is Haar, giving the required inner regularity for their scaled
product.

`compact_image` takes $S$ to be the image of $D\times E\times K_0$
under the continuous map

$$
 (d,(x,n),k)\longmapsto k^{-1}j(d\,o(x))n k.
$$

Thus $S$ is compact and eventually contains every $P_b(x,n,k)$ above
$E$. `productChart` uses `joint_of_ae` again, now starting with
$(x,n)\in E$. This gives membership of the orbit point in $S$ and,
by `onRegion`, equality of $W_b(f(x,n))$ with the product at $q$.

Each factor satisfies the first clause for this same $S$. Equality of
the ambient quotient measures gives the same scaled marginal, and
equality of the ambient points gives the same orbit map by evaluation
on coset representatives. Thus `productMass` applies to the whole
finite family, including the empty family. It yields `PositiveMass`
for $W_b\circ f$ on $f^{-1}(K)$. Finally `positiveMass_map` uses the
measurability of $K\cap W_b^{-1}([c,M])$ to identify its measure with
that of its preimage under $f$. This preserves the uniform lower bound
without any injectivity requirement on $f$.
