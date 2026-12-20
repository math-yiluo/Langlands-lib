# Mixed arithmetic complexes and direct images

Fix a finite field $k$, a prime $\ell$ invertible in $k$ and an embedding
$\iota$ of the coefficient field into $\mathbf C$. On a separated finite
type $k$-scheme $X$, `ArithmeticMixed ι X` consists of bounded constructible
complexes whose canonical Weil realization has a real upper weight bound
in the sense of `WeilMixed`. Thus a single $w$ bounds the weights of the
ordinary cohomology sheaves in degree $j$ by $w+j$ for all $j$.

`ArithmeticMixedStatement` asserts triangulated closure and closure under
retracts. For a separated finite type map $f:X\to Y$ it asserts that
$f^*$, $Rf_*$ and $Rf_!$ preserve mixedness. The latter is computed using
any compactification. The statement includes preservation of bounded
constructibility by $Rf_*$ and a natural isomorphism between its Weil
realization and the Weil direct image of the realization.

This is an arithmetic consequence of `MixedDualStatement` and of the
geometric fibre comparisons for the three functors. The mixedness principle
comes from Deligne, *La conjecture de Weil. II*, Theorem 6.1.2 and Corollary
6.1.11, pp. 243–246. The comparison of functors is specific to the
condensed and Weil models used here.
