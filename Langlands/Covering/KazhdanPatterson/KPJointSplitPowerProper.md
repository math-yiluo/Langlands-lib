# Compact support in the diagonal root variable

For a positive integer $n$, `isCompact_preimage_diagonal_pow` proves
that the preimage of a compact subset $V$ under $z\mapsto z^n$ on the
ordinary norm-one diagonal group is compact.

First, on the rational diagonal subgroup, every fibre of this power
map is finite. Indeed, fixing one ordered root leaves a choice of a
pair of $n$th roots of unity. Here `rationalDiagonal_pow` and the
injectivity of the rational diagonal identify powers entrywise. The
rational subgroup is closed and discrete, so a compact set contains
only finitely many rational powers.

Write $d$ for `diagonalDegree` and $l$ for `diagonalFlow`. If $z^n\in V$,
the reduction theorem `exists_compact_diagonal_reduction` gives a
rational diagonal $a$ with $az=l(d(z^n)/n)y$, where $y$ runs over a
fixed compact set. Consequently $az$ lies in a compact set $A$. As the
diagonal group is abelian, $a^n$ belongs to the product of the image of
$A$ under powering with $V^{-1}$. This product is compact. Only finitely
many $a$ occur, so the closed preimage of $V$ is contained in a finite
union of translates of $A$.

Applying this result to `compact_splitCoverAbelKernel_pow` gives
compact bounds for the root $z$ and for the shear and compact
variables $x$ on the nonzero locus. For a compact covering test $u$ and
a jointly continuous complex weight $w$, `splitCoverAbelTest` is the
compactly supported continuous function

$$
 z\longmapsto \int w(z,x)\,\texttt{splitCoverAbelKernel}(u,z,x)\,dx.
$$

The measure is the product of the given additive and compact Haar
measures. The argument for the ordinary transform in `KPJointSplitAbel`
applies to these compact bounds. Each continuous weighted slice is
integrable, and integration over a fixed compact set gives continuous
dependence on the root. The same root bound applies to the integral.
