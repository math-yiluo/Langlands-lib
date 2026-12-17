# Jets of fixed polynomial order

`Langlands.AffineJet.orderLocus_spec` proves
[`OrderLocusStatement`](JetSpecialization.md) for any coordinate type $J$.
Let $D$ be a polynomial over $k$ and fix $d<N$. Regard each coefficient
of $D$ as a constant power series. Write $c_j$ for the resulting jet
polynomial in degree $j<N$.

A prime belongs to `orderLocus N D d` exactly when it contains every $c_j$
with $j<d$ and omits $c_d$. Thus the locus is the intersection of the
principal open of $c_d$ with the common zero locus of the image of
$\{j\in\mathrm{Fin}(N)\mid j<d\}$ under $c$. This proves local closedness.
When $d=0$ the common zero locus is the entire spectrum.

For a field map $\varphi:k\to K$ and an arc $a:J\to K[[X]]$, the prime
`point φ (truncate N a)` is the kernel of evaluation at the truncated arc.
The extension formula in
[`polynomialTruncation`](../Algebra/AffineJet/PolynomialTruncationProof.md)
gives
$$
  c_j(\operatorname{truncate}_N a)=[X^j] D^\varphi(a),
$$
where evaluation on the left uses $\varphi$ on coefficients and
$D^\varphi$ has its coefficients mapped to $K$ by $\varphi$. Indeed,
`PowerSeries.map φ` sends each constant series to the constant series
of its image, so `MvPolynomial.eval_map` and `MvPolynomial.eval₂_map`
identify the coefficient map on the right with `PowerSeries.C.comp φ`.

Every natural number below $d$ defines an index in `Fin N` since $d<N$.
The kernel conditions therefore say precisely that the coefficients
below $d$ vanish and the coefficient at $d$ is nonzero.
`PowerSeries.order_eq_nat` identifies these two conditions with order $d$.
