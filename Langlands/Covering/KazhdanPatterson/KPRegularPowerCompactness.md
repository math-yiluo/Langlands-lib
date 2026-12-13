# Compactness of matrix roots over the regular semisimple locus

`KPRegularPowerCompactnessStatement` asserts that for a nonarchimedean local field $F$, a positive integer $n$, and a compact set $C$ of regular semisimple elements of $GL_r(F)$, the set of all $X$ with $X^n\in C$ is compact. This gives support control for pullbacks of functions on the regular semisimple locus.

## Proof

The proof of `kpRegularPowerCompactness` uses the eigenspace argument for regular centralizers from `Langlands.BaseChange.RegularCentralizer`. Over an algebraic closure, a matrix $Z$ with separable characteristic polynomial has a spanning family of eigenvectors with one-dimensional eigenspaces. A commuting nilpotent matrix $Y$ preserves each eigenspace and acts there by a nilpotent scalar. Thus $Y=0$, and the conclusion descends to $F$ by injectivity.

Normalize a matrix $X$ by setting $Y=tX$. If its entries have absolute value at most one, take $t=1$. Otherwise take $t$ to be the inverse of an entry of largest absolute value. Both $t$ and all entries of $Y$ lie in the compact unit ball, and either $t=1$ or some entry of $Y$ equals one.

Inside the product of those balls with $C$, impose this last closed condition together with

$$
 ZY=YZ,\qquad Y^n=t^n Z.
$$

The resulting closed set is compact. Every triple in it has $t\ne 0$, since otherwise $Y$ would be nilpotent and hence zero, contradicting the normalization. Its continuous image under $(t,Y,Z)\mapsto t^{-1}Y$ is exactly the required set of roots in matrix space. A matrix with invertible positive power is invertible, and the topology of $GL_r(F)$ is induced by its inclusion into matrix space. This proves compactness in the group.
