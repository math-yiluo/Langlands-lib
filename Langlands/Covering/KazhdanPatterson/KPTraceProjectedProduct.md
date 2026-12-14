# Product tests supported over restricted products

Let $q:\prod'_i(G_i,K_i)\to H$ be a quotient homomorphism in the topological sense. Suppose $p:H\to\prod'_i(R_i,U_i)$ is proper, with $p(q(x))_i=a_i(x_i)$ for continuous maps $a_i$. Assume $U_i$ is compact for almost all $i$.

`kpTraceProjectedProduct` records a complex function $k$ on $H$ whose pullback is the product of continuous compactly supported local functions $f_i$. Almost everywhere in the index set, $f_i$ is one on $K_i$ and its nonzero set projects into $U_i$. This condition permits the nonzero set to extend beyond the lifted level when working with a finite cover.

`kpTraceProjectedProduct.global` proves continuity and compact support under the stated assumptions and Hausdorffness of $H$ and the $R_i$. Continuity descends from `kpTraceRestrictedTest.continuous`. The images under $a_i$ of the closed supports are compact and are contained in $U_i$ for almost all $i$ by closedness of those levels. Their box is compact by `kpTraceRestrictedTest.compact_box`. Its preimage under $p$ contains the nonzero set of $k$ since a zero factor annihilates the finite product.

Now assume $a_i$ proper and $U_i$ compact open almost everywhere, and impose the topological group and centrality hypotheses of `split_product` from `KPTraceCentreFactorization`. Write $e:H\simeq P\times M$ for the split equivalence. `kpTraceCentreCoordinates.exists_normalized_product` supplies local central Haar measures $m_i$ and a nonzero complex constant $c$ independent of both the character and the tests. For every continuous character $\omega$ of the centre of $M$ with local restrictions $\chi_i$ and every such product satisfying
$$f_i(zg)\chi_i(z)=\mathbf{1}_{U_i}(a_i(z))\quad(g\in K_i,\ z\in Z(G_i))$$
outside a finite set, the central average of the split average of $k$ at the second component of $e(q(x))$ is
$$c\prod_i\int_{Z(G_i)} f_i(zx_i)\chi_i(z)\,dm_i(z).$$

Restricting the proper projections to the closed centres preserves properness. Apply `kpTraceCentreNormalization` to those maps and the split centre measure. Compatibility at the identity follows from the coordinate formula for $p\circ q$. The resulting reference functions agree with the required indicators outside a finite set. The global reference integral gives $c$, and `split_product` gives the identity.
