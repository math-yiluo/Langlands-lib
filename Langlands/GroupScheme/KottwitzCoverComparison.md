# Inner comparisons on finite products

`KottwitzCoverComparison.Inner` expresses the Galois discrepancy condition
used in `KottwitzKillingCoversStatement` and `KottwitzKillingWeilStatement`.
For a family $e$ over a field cover and a coefficient automorphism $\sigma$,
write $e^\sigma$ for evaluation after the arrow of $\sigma$. There must be a
point $c$ on the cover such that $e^\sigma=e\circ\mathrm{Int}(c)$ after
pullback to every test scheme. The choice of $c$ can depend on $\sigma$.

The lemmas in the `Inner` namespace follow by composing these identities.
A rational isomorphism uses the identity point. The inverse family has
conjugator $e(c^{-1})$. If $d$ is the conjugator for a second family $f$,
then $f\circ e$ has conjugator $e^{-1}(d)c$. In these formulas the family
is evaluated at the identity of the cover. Naturality transports the
point calculations to arbitrary tests. To refine a comparison defined over
a normal extension, restrict the larger field's automorphism to the smaller
field and use `GaloisCocycle.arrow_coverMap`.

`product` uses `piPointsEquiv` to act on every coordinate. The projection
formula `product_proj` verifies `inner_product` with the tuple of the
individual conjugators. It also gives `product_inclusion` by considering
the distinguished coordinate and the other coordinates, where the inserted
points are identities. No coordinate is chosen in forming the product.
