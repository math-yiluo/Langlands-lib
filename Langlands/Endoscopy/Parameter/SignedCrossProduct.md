# The signed cross product at zero

AGIKMS, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, Lemma 4.4.4(2) compares a ratio of packet pairings with $\beta(\psi)/(\beta(\psi_+)\beta(\psi_-))$. Corollary 4.5.3 on p. 97 uses Proposition 4.5.2 to express the latter by a signed quotient of modified gamma factors. This module establishes the calculation for products over individual GL Arthur summands, with the comparison scalars specified by analytic continuation of those products.

For a finite family $Y$ of common parity and a partition into two parts $Y_+$ and $Y_-$, put $c=|\mathrm{pairOverlap}|$. By `infinitesimalPairs_split`, $c=r(Y)-r(Y_+)-r(Y_-)$. Define `signedCrossProduct` as $(-1)^c$ times the product of gamma quotients between opposite sides. The product and exponent splittings give

$$P_Y(z)=P_{Y_+}(z)P_{Y_-}(z)\,\mathrm{signedCrossProduct}(z),$$
$$b(Y)=b(Y_+)+b(Y_-)+c+\mathrm{crossSum},$$

where $P$ denotes `signedProduct` and $b$ denotes `betaExponent`. The first identity is pointwise, including at any zero of a denominator under Lean's convention for division.

`signedCrossProduct_order` multiplies the analytic extension of the cross product by the constant sign. For `signedCrossProduct_ratio`, uniqueness of continuation identifies the three supplied values with the signs $(-1)^b$. These are nonzero, so cancellation using the exponent splitting gives the ratio as the continued value of the signed cross product. For tempered classes, each cross term has zero order difference, leaving exactly $(-1)^c$ as in the sign calculation of Corollary 4.4.5.

This argument does not prove the operator identity for $\beta$, its relation to packet pairings, or the passage from the expanded product to a single quotient for direct sums. Its common-parity calculation can be applied whenever the three continuation hypotheses hold. It makes no claim that those hypotheses for the representation-theoretic scalars hold outside the scope of Proposition 4.5.2.
