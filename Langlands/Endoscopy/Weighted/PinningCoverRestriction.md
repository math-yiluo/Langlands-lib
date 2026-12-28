# Restrict a pinning along an inclusion of covering groups

The geometric term in the comparison of Mœglin–Waldspurger I.6.3 (13), p. 164, motivates this inverse construction to `PinnedTorus.CoverExtension`. It is a calculation with pinnings and torus complexes.

Let $f:C\to C_1$ be the identity in degree one, and let $T$ be a pinning on the larger complex. `CoverRestriction` specifies an equivariant injection $\varphi:J\to J_1$ over the common adjoint group and a smaller torus embedding. The torus square commutes and any element of $J$ mapping into the large torus belongs to the small torus. Regularity must descend along the degree-zero map. The only required image conditions on the pinning elements are for the conjugator, the coroot product as a group element and the Springer representative.

`smaller` lifts the conjugator and the Springer representatives through the injection. The preimage condition applied to the coroot product recovers its small torus coordinate. Multiplying these lifted group elements by the lifted Galois discrepancy gives an element mapping to the original splitting cochain in the large torus. A second application of the preimage condition gives its coordinate in the small torus. The original regularity descends. Injectivity verifies the splitting identity, and the square of differentials gives the required adjoint equation.

`extend` shows that any extension of this smaller pinning using the same group map and the original large torus embedding recovers $T$. It compares the embeddings, conjugator, twisted origin, degree-one coordinate, both words and splitting cochain separately.
