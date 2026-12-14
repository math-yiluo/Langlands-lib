# Fixed fields of periodic Witt Frobenius

For a perfect field $k$ of characteristic $p$, let $L$ be the fraction field of $W(k)$, with Witt Frobenius $s$. For an extension $J$ of $\mathbb Q_p$ with automorphism $f$, `VirtualWitt.PeriodicEmbedding` records a homomorphism $i:J\to L$ compatible with the specified $p$-adic scalars and intertwining $f$ with $s$, whose image is exactly the fixed field of $s^r$. These are the coefficient conditions of `VirtualDatum.IsVirtualFrame`.

The construction `ofEquivariant` proves the image condition whenever $J$ is cyclic of degree $r$ with generator $f$. First, an integral Witt vector fixed by Frobenius has each coordinate in the prime subfield, hence comes from $W(\mathbb F_p)\simeq\mathbb Z_p$. Clearing a power of $p$ proves the corresponding assertion for fractions.

For $s^r(z)=z$ and $b\in J$, the sum $\sum_{n=0}^{r-1} i(f^n b)s^n(z)$ is fixed by $s$, so it lies in the image of $i$. The same conclusion holds when the coefficients $f^n b$ are replaced by the coordinates of any element of $J\otimes_{\mathbb Q_p}J$ under the cyclic splitting, by linearity in the first factor and tensor induction. Surjectivity of `cyclicTensorHom` gives the coordinate vector supported at zero with value one, recovering $z$ itself. The reverse inclusion follows from $f^r=1$.
