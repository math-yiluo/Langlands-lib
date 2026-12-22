# Evaluating products of parameters on a common torus cover

`WeilEvaluationStatement` uses the model of Kaletha, *Covers of reductive
groups and functoriality*, (2.2.1), Proposition 2.2.2 and Corollary 2.2.4,
pp. 12–14, to account for the product of characters in the proof of
Proposition 4.5.1, p. 67 (`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).
The common torus can be the auxiliary torus $S_1$. The statement uses
`IsOrdinaryTorusLLC` and `BoundedCochainLifting` of the module `Torus`
as explicit hypotheses.

Let $p=(s,\eta)$ belong to `UniversalTorusCover`. A parameter has a
cocycle label $t$ and a cochain $c$ with $\partial c=t^{-1}$ after
inflation to the Weil group. Write $c=bz$ with $b$ bounded of the same
label and $z$ an ordinary continuous cocycle. `HasWeilValue` records the
formula
$$
 v=\eta(t,b) L(z)(s).
$$
The label is retained throughout, including when $q$ is not surjective.
The character $L(z)$ uses the ordinary torus correspondence.

Each parameter gives a continuous character of the pseudo-universal
cover with this graph. On a kernel element $\kappa$ its value is
$\kappa(t)$. Ordinary cocycles have the ordinary values at $s$. Values
are independent of the decomposition, and products and quotients of
values evaluate the products and quotients of both the labels and the
cochains. Thus after pulling characters up to a common cover one can
compare their parameters before descending to finite covers.
