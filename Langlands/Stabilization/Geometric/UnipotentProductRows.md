# Completeness of the extended product rows

For the enlargement from $V$ to $S$ in Arthur, *A stable trace formula I.
General expansions*, §8, (8.1), and §10, p. 140, consider the two transfer
matrices at $V$ and $S$. We use the support and adjoint identities of
`TransferRowsStatement` from §5, (5.3)–(5.5) and pp. 77–78. The following
argument derives the vanishing part of `ProductLaws` by finite linear algebra.

Assume `OrdinaryProducts`, so that every ordinary label on a part containing
an extended product is an ordinary product with first factor on the specified
original part. At the extra places assume the ordinary orbital integrals are
linearly independent. `SpansOrbital` requires that each of them lies in the
linear span of the extended orbital integrals there. Applying the coordinate
at $t$ to a finite expansion of the orbital integral at $k$ gives
$\sum_\ell c_\ell\Delta(\ell,t)=[k=t]$ in `SpansOrbital.inverseRow`.

`OrdinaryProducts.single_product` expresses the unit row at $\mu\times k$
as a finite sum of transfer rows at $\delta\times\ell$ with coefficients
$\Delta^{-1}(\mu,\delta)c_\ell$. At an ordinary product the calculation
separates into the two inverse identities by `OrdinaryProducts.transfer`
and injectivity of the product map. At every other index all summands
vanish by part support and `OrdinaryProducts`.

For an extended label $d$ outside the product image, pair the row identity
with the column of inverse entries at $d$. The other adjoint identity
annihilates each summand. Thus `product_of_inverse_mem` shows that the
inverse row at any ordinary product is supported on extended products.

Finally, suppose $\Delta(d,\mu\times k)\ne 0$. The diagonal adjoint identity
at $\mu\times k$ supplies an extended label in its inverse support, hence
an extended product on the part of $d$. The diagonal identity at $d$ gives
an ordinary label $a$ on that part with $\Delta^{-1}(a,d)\ne 0$.
Now $a$ is an ordinary product, so the inverse support result makes $d$
an extended product as well. `product_of_entry` gives this conclusion for
every extended label. `productLaws` specializes it to elliptic summands and
combines it with multiplicativity.
