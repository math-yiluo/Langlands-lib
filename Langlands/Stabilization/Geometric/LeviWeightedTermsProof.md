# Proof of the weighted conversion at a fixed Levi

`leviWeightedTerms` proves `LeviWeightedTermsStatement`. The calculation implements the exchange of sums after (10.9) on pp. 135–136 of James Arthur, *A stable trace formula I. General expansions*. It pairs the two sides of (7.1) against a single weighted row in each semisimple part.

Let $p$ be a part. Write $A_p$ for the invariant basis, $B_p$ for the extended basis and $W_0$ for the extension of the given values by zero off the extended orbital domain. Use the functional

$$
 \lambda_p(x) = \sum_i (A_p^{-1}x)_i W_0(p,i).
$$

Here the inverse denotes the coordinate map. By the definition of transfer, $\lambda_p(B_p(j))=T_W(p,j)$. The embedding of the coordinates at $p$ into the full index set commutes with the linear combination. This also shows that a nonzero transferred value requires some nonzero $W_0(p,i)$.

The proper sum in the part is the linear combination of the vectors $B_p(j)$ attached to all pairs with image $(p,j)$. Applying $\lambda_p$ gives the proper weighted terms by linearity. Applying it to the reconstruction of the residual in $B_p$ gives the distinguished weighted terms. In the quasi-split case the residual coefficient vanishes outside the extended domain by `Covers`, and outside the stable domain within it by the smaller-group hypothesis. This permits the stable restriction. Applying $\lambda_p$ to the proper sum plus the quasi-split correction gives the endoscopic sum directly from its coordinates. The use of $W_0$ agrees there with $W$ by `Covers`.

For a bounded test region the support criterion follows by intersecting each locally finite family with the parts meeting the region. In general apply `WeightedSupport` to the invariant input parts and to the parts of nonzero lower fibres. Local finiteness of the latter follows from `properExpansion`. Outside the union of the two resulting finite sets, either the weighted row is zero or both input vectors are zero. In the latter case the residual and endoscopic coordinates are zero as well. Each selected part has finite coordinate supports. The map forgetting the image of a pair is injective on the disjoint union of the fibres since its image index is determined by the pair. Consequently each total sum is a finite sum over the same parts followed by a finite coordinate sum. Adding the part identities proves the conversion.

Finally in the quasi-split case the proper vector plus its residual is the invariant vector. Thus (7.2) holds on all indices, and the supports on the two domains permit the ordinary specialization.
