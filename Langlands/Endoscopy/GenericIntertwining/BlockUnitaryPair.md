# The adjoint of the tempered GL permutation value

For a block permutation $w$, let $A$ and $C$ be normalized values at zero for $w$ on the original blocks and for $w^{-1}$ on the permuted blocks. The target of $C$ is indexed by $w^{-1}w$. `backValue` applies `inducedIdentityInv` to its output so the resulting linear map has the original induced space as target.

Suppose the blocks are irreducible and tempered over a $p$-adic field. Then `Operators.normalized_back` proves both inverse identities. For any Haar measure on $K=\mathrm{GL}_N(\mathcal O_F)$ and any invariant positive form $b$ on the original inducing representation, `normalized_compact` and `normalized_adjoint` give

$$
 \langle Af,Ah\rangle_{w}=\langle f,h\rangle,\qquad
 \langle Af,g\rangle_{w}=\langle f,\operatorname{backValue}(C)g\rangle.
$$

Both pairings integrate over $K$ itself. The target pairing first sends both tensor arguments back to the original order by inverse reindexing. The form is conjugate linear in its first variable.

## Proof and origin

By `of_value`, realize both prescribed values with compatible block presentations. Apply the normalized cocycle to $w^{-1}w$ at zero. The empty inversion product is one, so `jacquetValue_one` identifies this composite with `inducedIdentity`. Composing with its inverse gives a left inverse. Surjectivity follows from `unitaryIsomorphism` using tempered unitarity of every block. This proves the right inverse as well.

For the measure comparison, `haarRescaleAtOpenEmbedding` gives an ambient Haar measure whose pullback under the open inclusion of $K$ is the chosen Haar measure. Mapping back along the inclusion gives the restriction to $K$ exactly. Apply `BlockPermutationPairing` to this ambient measure and insert the inverse of $g$ into the isometry identity.

The permutation conventions and comparison problem come from AGIKMS v3 (arXiv:2410.13504), §1.7, pp. 24–25, Theorem 1.8.1, p. 27, and §§2.1–2.3. For the adjunction context see Arthur, *The Endoscopic Classification of Representations* (2013), §2.3, pp. 82–83, (2.3.8)–(2.3.10) and Proposition 2.3.1 under its induction hypotheses. The argument here derives the compact identities for GL at the tempered point using the block cocycle and the continued integral comparison.
