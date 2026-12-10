# Cyclic geometric sums over row orders

`cyclicGeometricOrderSum` computes the sum of \(\prod_{i=0}^{r-1}(\zeta^i)^{d_i}\) over the nonnegative row orders with \(\sum_i d_i=N\), for a primitive \(r\)-th root \(\zeta\). The sum is one if \(r\) divides \(N\) and zero otherwise.

The proof reindexes the roots-of-unity factorization to obtain \(\prod_i(1-\zeta^i X)=1-X^r\) in the formal power series ring. Each row series inverts its factor. The series with coefficient one at every multiple of \(r\) and zero elsewhere inverts \(1-X^r\), so it equals the product of the row series. The coefficient-of-product formula sums over finitely supported order functions. Each order is at most \(N\), which identifies those functions with the bounded tuples in the statement.

This is the coefficient identity in Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*, Canadian Journal of Mathematics 43 (4) (1991), V.12, p. 879. [Paper](https://doi.org/10.4153/CJM-1991-049-5)
