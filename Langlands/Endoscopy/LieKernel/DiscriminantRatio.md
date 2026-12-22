# Ratio of discriminants in a nonstandard correspondence

Fix a [Levi triple](../Nonstandard/Triple.md) over a characteristic-zero nonarchimedean local field $F$ with algebraic closure $K$. For a root $\beta_i$ of the second group, its pullback is $b_i\alpha_{\tau i}$, where $\alpha_{\tau i}$ is the corresponding root of the first. Use **all** roots, including both signs, in

$$
c=\prod_i b_i\in F^\times,\qquad r=\sqrt{|c|_F}.
$$

`DiscriminantRatioStatement` asserts $r>0$ and, for every regular toral parameter $X$ and every pair of rational realizations $x,y$ in the stable classes of $X,jX$ respectively,

$$
D_B(y)=cD_A(x),\qquad
0<\delta_A(x),\qquad
\delta_B(y)=r\delta_A(x).
$$

$D$ is `lieDiscriminant` and $\delta$ is `lieDiscriminantFactor`, the square root of the residue-normalized absolute value of $D$. The factor $r$ is independent of both the parameter and the rational orbits. It need not be one at small residue characteristic. This gives the conversion between raw and discriminant-normalized orbital sums at corresponding classes.

## Derivation

Extend the two discriminants to $K$ and conjugate to the pinned tori. By the [toral determinant formula](../Weighted/ToralDeterminant.md), the two products have factors $\alpha_{\tau i}(X)$ and $\beta_i(jX)=b_i\alpha_{\tau i}(X)$. Reindexing by $\tau$ gives the equality over $K$ and hence over $F$. Regularity gives nonvanishing. The empty product in the torus case gives $r=1$.

The root correspondence is that of J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue* (2006 manuscript), §1.7 pp. 13–15, `waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256 `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`. The ratio is a consequence of the signed root identities using the normalization in *Le lemme fondamental implique le transfert* (1997), §1.1 pp. 153–155, `waldspurger-1997-le-lemme-fondamental-implique-le-transfert`, SHA-256 `a3f4cec3908ab9bb74c8f9c4988091700951568daf279c9f1549222406dbba21`.
