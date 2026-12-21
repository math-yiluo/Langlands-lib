# A shifted segment across all GL weights

`jacquetBlock` proves [JacquetBlockStatement](JacquetBlock.md) assuming the
[single-eigenvalue identity](SegmentZeta.md) `SegmentZetaStatement`. The
comparison concerns one segment at a time. In the two intervals on p. 130
of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.4, the doubled centers are
$c=\pm(x+y)$, the length is $\ell=y-x+1$, and $n=2\alpha+1$. The proof
allows any integer $c$.

Write $P(c,\ell;s)$ for `initialBlock q Z n c ℓ s`, put $R=\sqrt q$, and let
$a_i=2i+1-n+c$ and $b_j=2j+1-\ell$. Expanding the string gives

$$
\prod_{j=0}^{\ell-1} P(c+b_j,1;s)
=\prod_{i=0}^{n-1}\prod_{z\in Z}\prod_{j=0}^{\ell-1}
  \operatorname{blockTerm}(q,zR^{-(a_i+b_j)},1,s).
$$

`reorder_string` interchanges the two finite products and then moves the
product over $j$ inside the multiset product. For $c=0$ the right side is
`initialString` at every $s$, including when $\ell=0$.

For $\ell>0$, $q>1$ and all $z\in Z$ nonzero, `quotient_weights` intersects
the punctured neighborhoods supplied by `SegmentZetaStatement` for each
$i<n$ and each $z$ in the finite support of $Z$. On this common neighborhood,
all factors $\operatorname{blockTerm}(q,zR^{-a_i},\ell,s)$ are nonzero, so
their product $P(c,\ell;s)$ is nonzero. Dividing the displayed identity by
this product and distributing division over both $i$ and $z$ leaves the
single-eigenvalue quotient for each pair. Its value is
`rawZetaTerm q z` applied to $a_i,\ell,s$, giving `JacquetGamma.raw` after
multiplication. Only the neighborhood construction uses the support. Both
products count every occurrence in $Z$, and empty products have value one.

The comparison precedes the reflection of GL weights and evaluation at zero
in *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §7.4, pp. 129–131 (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
