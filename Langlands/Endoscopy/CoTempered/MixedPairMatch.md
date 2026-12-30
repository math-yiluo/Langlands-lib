# The twisted Levi match of blocks carrying twisted automorphisms

[`TwistedGL.HasTwistedLeviMatch`](../TwistedGL/RecoverRowMatchStatement.md) asks for
three things about blocks $J$ of a shape $B$ and a permutation $w$ of the blocks:

- the reversed shape permuted by $w$ is $B$;
- the pinned pullbacks of $J$, permuted by $w$, form blocks $J'$ of $B$;
- the block tensor of $J'$ is isomorphic to the block tensor of $J$ as a representation
  of the Levi subgroup.

## Proof

In `hasTwistedLeviMatch_of_equivalences`, $w$ undoes the reversal of the blocks,
$\operatorname{rev}(w^{-1} i) = i$. Suppose the blocks $\pi$ carry equivalences
$e_i: \pi_i\circ\theta\cong\pi_i$. Take $J=\pi$ and let $J'$ be `twistedBlocks π`.
The first two conditions follow from `permutedShape_reverse_eq` and
`thetaBlocks_permuted_heq` of [`MixedPairTransport`](MixedPairTransport.md).
For the third, `Langlands.Classification.SegmentSocleDerivativesProof.blockTensorEquiv`
applied to $e$ gives the required Levi equivalence
$\bigotimes_i e_i:\bigotimes_i J'_i\cong\bigotimes_i J_i$.

For the two-block shape and the transposition of the blocks, Arthur's actions `P.action`,
`Q.action` of two Arthur rows give such equivalences, namely `pairEquivalences` of
[`MixedPairTwisted`](MixedPairTwisted.md).
