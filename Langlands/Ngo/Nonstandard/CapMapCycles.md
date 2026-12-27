# Transport of cohomology products on cochain complexes

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4.6–7.4.9 and Proposition 7.7.4, uses cap products on varying bases. This module proves an auxiliary compatibility for the cochain models of such pairings. It treats all degrees $i+j=n$.

Let $F$ be additive, homology preserving and strong monoidal between the Grothendieck abelian braided closed monoidal categories of `CapCycles.product`, with additive tensor in both variables. Assume that $F$ preserves the coproducts indexed by pairs of degrees with fixed sum. Write $FP$ for termwise application to $P$. The theorem `CapCycles.map_product` compares two maps from $H^i(FP)\otimes H^j(FK)$ to $F(H^n(P\otimes K))$. One takes the product first and then applies cohomology to the tensor comparison of complexes, followed by the homology comparison. The other compares the two input cohomologies first, then applies the tensor comparison and $F$ of the original product.

`compareCycles` identifies cycles of the mapped complex with images of cycles. Its compatibility with cycle inclusions and projections to cohomology follows from the corresponding short complex identities. For `map_cycles`, compose with the image of the cycle inclusion, which is monic. On the $(i,j)$ summand, the tensor comparison of complexes is the given comparison of $F$ on the two terms. Its naturality identifies the two images of the tensor of cycles. Finally, `CapCycles.ext` reduces equality on cohomology to equality on cycles. The product formula on cycles and naturality for the projections give the claim.

This computation concerns cochain tensor products. Passing to the derived tensor product also requires compatibility with localization.
