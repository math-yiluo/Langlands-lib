# The proper Levi coefficient

For $u=d\theta$ put $D(u)=|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}$. The determinant in `inverseLeviDet` uses transport of heights in the coordinates of `LeviHeight` and the subspace `centralHeights`. `LeviHeightActionStatement` states the separate geometric identification of that transport and the regularity criterion for algebraic twists.

`ProperCoefficientStatement` asks for the following comparison on an arbitrary representative of a regular class $q$.

1. The value of `LeviDatum.coefficient` at $q$ is `mwWeight`, namely $w(M)^{-1}D(u)$, with $w(M)$ the cardinality of the rational normalizer quotient.
2. Given `LeviWeylCountStatement`, this weight is positive and equals
   \[
     \operatorname{orbitSize}(M)\,|W_0^M|\,|W_0^G|^{-1}D(u).
   \]
   The last three factors form `arthurWeight`. The order identity in the hypothesis allows cancellation because $|W_0^G|$ is finite and positive. The regularity of $q$ guarantees the determinant is nonzero.

This module states the comparison. The first part uses no Weyl count hypothesis. The second part is numerical and also applies with the identity twist. It concerns coefficients and makes no assertion of invariance of operator traces.

## Source and normalization

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`), use one representative per conjugacy class. The separate central factor on p. 1206 is excluded from $D(u)$. Arthur, *The Endoscopic Classification of Representations*, §3.1, (3.1.1), p. 124 (`arthur-2013-endoscopic-classification`), uses all Levi subgroups containing the minimal Levi and the ratio $|W_0^M|/|W_0^G|$. For $\theta=1$ the displayed equality gives the exact conversion between these indexing conventions. Following the orbit count of `ProperLevi.Weight`, `mwWeight` uses the reciprocal of the factor $w(M)$ printed on p. 1205.
