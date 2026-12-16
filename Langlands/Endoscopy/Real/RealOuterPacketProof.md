# The outer character sum for real even special orthogonal groups

`Langlands.Endoscopy.Real.realOuterPacket` proves
[`RealOuterPacketStatement`](RealOuterPacketStatement.md) by supplying all
six arguments of `RealOuterPacketStatement.of_blocks`. The result compares
the two representation sums in the finite dual centralizer case. The
comparison holds for every correction character and retains the hypotheses
on the paired packet, the refined correspondence and the connected traces.

## Finding the outer component

Let $\varphi$ be a stable real Weil section satisfying `IsL` on its standard
image. In `OrthogonalBlockExistenceStatement.realWeil`,
[`orthogonalSection`](OrthogonalSectionProof.md) identifies the dual
centralizer with the special orthogonal centralizer of that image.
The real Weil criterion from
[`Langlands.commutingSemisimplicity`](../../Weil/CommutingSemisimplicityProof.md)
uses the semisimplicity test on $\mathbf C^\times$ to obtain complete
reducibility. Thus [`orthogonalBlockExistence`](OrthogonalBlockExistenceProof.md)
turns finiteness of the dual centralizer into a decomposition into pairwise
inequivalent irreducible orthogonal blocks.

The stability comparison in `orthogonalSection` and the criterion in
[`orthogonalBlockCentralizer`](OrthogonalBlockCentralizerProof.md) give an
odd-dimensional block. The latter theorem also gives finiteness of the full
centralizer. Write $p$ and $p_0$ for the surjections from the full and special
centralizers supplied by
[`orthogonalBlockQuotient`](OrthogonalBlockQuotientProof.md). A preimage
under $p$ of the class of the coordinate vector of the odd block has
component $-1$, since its additive determinant is the block dimension modulo
two. This proves existence of an outer element.

## Comparing lifts

[`evenOuterPacket`](EvenOuterPacketProof.md) identifies the connected
pairing quotient with the determinant kernel via $\kappa$. Its formula for
inclusion agrees with the one for $p_0$ and $p$, giving the square in
`RealPacketProjection`. The reduction uses this same $\kappa$ to transport
each connected pairing.

For a finite refinement $b$ onto the full centralizer, apply the packet
comparison to the continuous reflection action and $p\circ b$. If $b(r)$
has component $-1$, `RealPacketProjection.outer` gives the required
nonidentity inverse component. The corrected refined sum at $r$ has a
unique value. Its equivalence with the weighted sum for arbitrary bounded
extensions transfers unique existence to the latter sum.

If $p(b(r'))=p(b(r))$, the inverse component is unchanged. Apply the
comparison at $r'$ and then `evenExtensionSum_eq` to replace $r'$ by $r$
in the extension sum. Both its weight and its component operator depend
on the lift only through the displayed quotient class. This gives the
claimed equivalence for every proposed sum value.

The weighted sum is the representation side of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[Appendix E.1, pp. 195–197, especially (ECR), items (5)–(6)](https://arxiv.org/abs/2410.13504v3).
The containment convention, correction of the Hilbert representative and
evaluation of the dual character at the inverse follow Kaletha–Mezo,
[§5.2, (5.2.5) and the paragraph after Lemma 5.2.5, and §6.1, (6.1.1)](https://arxiv.org/abs/2605.06922v1).
Constructing the packet, identifying the Whittaker correction and comparing
with a transferred stable character lie outside this result.
