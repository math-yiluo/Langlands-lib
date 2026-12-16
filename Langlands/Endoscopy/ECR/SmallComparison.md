# From the two Jacquet diagrams to a discrete packet derivative

This module combines the two comparisons in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix C.3–4](https://arxiv.org/abs/2410.13504v3) for the single-copy case of the reduction in §5.2. It keeps the component restriction in §1.6 (ECR2) at both endpoints.

## The source tests

`Spectrum.SourceTests` concerns a vector in the formal character space at the source rank. Its evaluation on the prescribed tests is the source distribution with the Arthur shift and the component index factor. In the full even orthogonal case it must also vanish on tests supported on the other component. This vanishing is a separate input about transfer.

`SourceTests.eq_packet` uses `support_shift` and `distribution_shift` to give the weighted packet sum on the prescribed tests. For the full even orthogonal group it decomposes every test into its two components, assuming `ComponentTests`. A determinant twist acting on the packet makes the weighted sum vanish on the other component by `PacketAction.vanish`. For other kinds the prescribed tests already include every test. Linear independence of irreducible characters now identifies the source vector with the weighted packet vector.

## The diagrams

`Spectrum.SmallComparison` specifies two `SmallFactor` data, with the orders counting selected copies on the two sides of the occurrence vector. There is an ambient endomorphism $F$ on natural multiplicities across ranks. A bilinear ordinary transfer on the two stable subspaces intertwines their one-step derivatives with the complex extension of $F$ by the two-term formula. Its value on the starting packets lies in the embedded source rank with coordinates satisfying `SourceTests`. Its value on the terminal packets, restricted to the target rank, satisfies the target comparison on the prescribed tests.

`SmallComparison.diagram` constructs `JacquetDiagram` with a singleton input and coordinate restriction as output. `project_divided` computes the derivative of each input. The source calculation above identifies the transfer of the two starting vectors. For the target, `SmallFactor.finish_eq` identifies each normalized terminal vector with the specified stable packet sum. The small factor construction uses the signed twisted equality, twisted next vanishing and injective intertwining on each stable subspace.

`SignOccurrence.PacketDerivative.ofSmallComparisons` applies `ofDiagrams` with these data for every occurrence vector and the projection of a single block change. The packet derivative uses `DerivativeRank.coeff` in the degree counting copies of the chosen block, which is one by discreteness. Its construction requires the stated source and target pairing properties, character independence at both ranks and the even orthogonal component and twist hypotheses, including compatibility of the derivative with twisting when the target is even orthogonal. The module does not construct the representing groups, transfer maps, rank embeddings or sign of an irreducible representation.
