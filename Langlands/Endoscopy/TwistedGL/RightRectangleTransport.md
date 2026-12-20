# Transport of normalized operators along block equivalences

This module proves that normalized intertwining operators do not depend on how the
blocks are realized. It is the naturality used in the proof of Theorem 3.4.2 of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, pp. 72–73. There one representative
of each block is replaced by an isomorphic one. The modules
[`RightRectangleRows`](RightRectangleRows.md),
[`RightRectangleSquares`](RightRectangleSquares.md) and
[`RightRectangleProof`](RightRectangleProof.md) build on it.

Fix block data \(\pi',\pi\) on a block shape \(B\) over a p-adic field, with one
equivalence \(e_i\colon\pi'_i\to\pi_i\) per block. Inducing the \(e_i\) at a complex
parameter \(s\) gives
`inducedBlockMap` ([`SegmentInducedMaps`](../../Representation/NormalizedIntertwining/SegmentInducedMaps.md)),
\[
 \Phi_s\colon I_B(\pi',s)\to I_B(\pi,s).
\]
For a permutation \(\sigma\), let \(\Psi_s\) be the map that the inverses
\(e_{\sigma^{-1}(i)}^{-1}\) induce on the permuted data at the permuted parameter.

## Induced equivalences

`inducedBlockMap_symm_apply` and `inducedBlockMap_apply_symm` show that inducing the
inverse equivalences inverts \(\Phi_s\). Both compare values at each group element: there
`inducedEval_inducedBlockMap` gives the tensor product of the block maps, and
`PiTensorProduct.map_comp` composes them to the identity. `inducedBlockEquiv` packages \(\Phi_s\) as
an equivalence of representations.

## Unnormalized operators

`isIntertwiningIntegral_conj`: if \(A\) is the convergent intertwining integral for
\((\sigma,\pi,s)\) with respect to a Haar measure \(\mu\), then
\(\Psi_s\circ A\circ\Phi_s\) is the one for \((\sigma,\pi',s)\). The proof uses the
coordinate form `isIntertwiningIntegral_iff_coordinates`
([`InversionIntegralCoordinates`](../../Representation/NormalizedIntertwining/InversionIntegralCoordinates.md)).
The weak integral defining \(A(\Phi_s f)\) is pushed through the tensor product of the
\(e_i^{-1}\), a linear map on the coefficients. That map commutes with
the reindexing by \(\sigma\) (`PiTensorProduct.map_reindex_symm`), and on the integrand it
turns the coefficients of \(\Phi_s f\) back into those of \(f\).

`conjFamilyByBlockEquiv` conjugates a rational family \(P\) for \(\pi\) by \(\Phi_t\) and \(\Psi_t\) at
every parameter \(t\), using the compact pictures `compactBlockMap`. It keeps the
denominator (`conjFamilyByBlockEquiv_denAt`), and its value at \(t\) is \(\Psi_t\circ P(t)\circ\Phi_t\)
(`conjFamilyByBlockEquiv_value`). `isUnnormalizedPresentation_conj` and
`isSelfDualUnnormalizedPresentation_conj` show that conjugation preserves unnormalized
presentations. The second uses the self-dual Haar measure.

## Normalizing factors

`isBlockPairLPolynomial_congr` and `isBlockPairEpsilonFactor_congr` show that the
Rankin–Selberg L-polynomial and ε-factor predicates for a pair of blocks depend only on
the equivalence classes of the blocks. For positive ranks this is
`IsLanglandsPairLPolynomial.congr_equiv` and `IsLanglandsPairEpsilonFactor.congr_equiv`
([`AutomorphicPairFactors`](../../Correspondence/AutomorphicPairFactors.md)). For rank
zero both predicates do not depend on the blocks. `isInversionPairFactors_conj` applies
this to each inversion \((i,j)\) of \(\sigma\), through the pair \(\pi_i\) and the
contragredient of \(\pi_j\). The contragredient of \(e_j\) relates the two contragredients.

## Normalized operators

`isNormalizedPresentation_conj` keeps the factors \(L,\varepsilon\) and conjugates both
the presentation and the unnormalized presentation. The normalization identity at each
\(s\) is evaluated at \(\Phi_s f\) and mapped by the linear map \(\Psi_s\).
`isNormalizedValue_conj` concludes: if \(R\) is the normalized value of \((\sigma,\pi)\) at
\(s\), then \(\Psi_s\circ R\circ\Phi_s\) is that of \((\sigma,\pi')\). Regularity carries
over because the denominator is unchanged.

`normalizedValue_naturality` is the form used later. If \(R\) and \(R'\) are the normalized
values for \(\pi\) and \(\pi'\), then
\[
 R(\Phi_s f)=\widetilde\Phi_{\sigma s}\bigl(R'(f)\bigr),
\]
where \(\widetilde\Phi\) induces the permuted equivalences \(e_{\sigma^{-1}(i)}\). Indeed
`IsNormalizedValue.unique`
([`NormalizedValueUniqueness`](../../Representation/NormalizedIntertwining/NormalizedValueUniqueness.md))
gives \(R'=\Psi_s\circ R\circ\Phi_s\), and \(\widetilde\Phi\) inverts \(\Psi\).
