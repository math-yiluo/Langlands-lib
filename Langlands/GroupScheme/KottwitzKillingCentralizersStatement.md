# Comparing Killing forms through centralizers of split tori

`KottwitzKillingCentralizersStatement` concerns connected reductive groups
$G,H$ over a characteristic-zero field $K$ with equal Lie dimensions. Let
$m:M\to G$ and $n:N\to H$ represent the centralizers of two maps from split
tori. Suppose the full centers of $M$ and $N$ are represented by the same
$Z$ via $z$ and $w$. For their derived subgroups take simply connected covers
presented as finite products $\prod_t C_t$ and $\prod_t B_t$ over the same
index type. The ambient groups, $Z$ and the factors are explicitly affine.

Write $Q_G(X)=\kappa_G(X,X)$ for the self-pairing of the Killing form and
likewise for $H$. Assume $Q_G$ and $Q_H$ agree on $\operatorname{Lie}(Z)$
via the maps induced by $m\circ z$ and $n\circ w$. For every $t$ assume a
`KottwitzHilbert.TraceDecomposition` of index $r(t)$ comparing the restrictions
of $Q_G$ and $Q_H$ to the two factor Lie algebras. The maps are obtained by
differentiating the coordinate inclusion, the cover, the derived inclusion
and the centralizer map in succession. The conclusion is a trace decomposition
of index $\sum_t r(t)$ on the two full Lie algebras.

This internal reduction combines `Lie.CentralDerivedSumStatement` with
`KottwitzKillingAssemblyStatement` and `KottwitzKillingZeroWeightStatement`.
The geometric link is the identification of the Lie algebra of a torus
centralizer with the zero weight space. In characteristic zero the Lie
algebra of the semisimple cover is perfect, and projecting onto any factor
preserves perfectness. The factor match and the values of $r(t)$ are input
data, so the reduction makes no assertion about their existence or any
relation to split ranks.
