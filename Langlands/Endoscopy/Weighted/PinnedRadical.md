# Rational descent of a pinned orbit

The regular semisimple orbit in `PinnedCell` is motivated by the choice of
Kostant lifts in Halleck-Dubé, *The weighted fundamental lemma for non-split
groups*, arXiv:2611.26750v1, Remark 2.3 and §§2.11, 16.6.2. This module
separates the rational conjugacy class needed for local normalization from
the choice of an integral section needed for globalization.

## The cohomological statement

Let $K$ be a separable closure of a field $F$ and $M/F$ an affine group
scheme locally of finite type. Suppose its Galois pinning data satisfy
`KostantGalois.PreservesPinning` for every $\sigma\in\Gamma=\operatorname{Gal}(K/F)$.
Write $U\subset M(K)$ for the subgroup corresponding under base change to
the positive unipotent radical of the split pinning.
`PinnedRadicalStatement` states two assertions.

* For every $x\in\mathfrak m(K)$ the map $\sigma\mapsto\sigma x$ is locally
  constant for the Krull topology.
* Every locally constant left cocycle $m$ on $\Gamma$ with values in $U$
  is of the form $m_\sigma=g^{-1}\sigma(g)$ for some $g\in U$.

These are the discreteness of the geometric Lie module and the vanishing
of first Galois cohomology expected for a split unipotent group. The module
states them and proves the following reductions.

## From the geometric orbit to a rational class

Use a `KostantChart` $D$ to read the two unipotent groups and the Lie
algebra in the original coordinates. `D.radical` is the inverse image of
$U^+$ and `D.cell r` is the inverse image of the orbit of $H+f$, with
$H$ regular in the Cartan and $f$ the negative tangent sum of $r$.
Assume `PinnedCellStatement`, invertibility of the Weyl order and unit
simple scales. Simple transitivity gives `unique_move`. For two fixed
points, every Galois translate of their unique transporter is another
such transporter. Thus `fixed_move` gives a fixed transporter.

If every conjugate of $x$ lies in its cell, take the unique $m_\sigma$
sending $\sigma x$ to $x$. Uniqueness applied to $\sigma\tau x$ proves
$m_{\sigma\tau}=m_\sigma\sigma(m_\tau)$. Equality of two conjugates of
$x$ implies equality of the corresponding transporters. This proves
local constancy from that of the orbit map in `descent_cocycle`.

`PinnedRadicalStatement.descend` uses the actual base change on group
points and assumes the translates of the origin in the chart have the
form $H'+f$ with $H'$ a Weyl translate of $H$. They lie in the same cell
by the geometric assertion. Write the cocycle as above. Then $g x$ is
fixed, so `GeometricLie.fixedEquiv` gives a rational Lie vector in the
cell. For an affine total space, `KostantChart.rational_move` descends
the fixed transporter by `GaloisPoint.mem_range_extend_iff_algebraic`
and obtains rational conjugacy of any two such vectors. The latter
argument only uses the geometric assertion. Neither argument constructs
an integral section or asserts uniqueness of a rational vector.
