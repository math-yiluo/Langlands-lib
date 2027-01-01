# Pinned pullback on symmetric inductions

This module derives two ingredients for the operators in `CuspidalReversalStatement`.
They apply to any block shape $B$ equal to its reversal.

## The Levi action in the two orders

The pinned twist on a block diagonal matrix applies the pinned twist in each block
and reverses the order. This is `TwistedGL.glTwist_leviEmbedding_field`.
Consequently, if the twist takes the reversed tuple of $x$ to the reversed tuple
of $y$, it takes $x$ to $y$. To see this with possibly unequal block sizes,
`twist_reverse_levi` uses injectivity of the Levi embedding to compare the
coordinates in equal shapes. Reading the equations at the reversed indices and
cancelling two reversals proves the result. The coordinate comparisons use
heterogeneous equality because the matrix sizes depend on the index.

Let $R$ be the reindexing of an external tensor product by reversal. For any
linear automorphism $A$ of the tensor product, `reverseAction A` is $R A R^{-1}$
on the tensor product in reversed order. If $A$ intertwines the Levi
representation with the pinned twist, then `reverseAction A`
intertwines the corresponding actions for the reverse tensor product. In
`twist_reverse_tensor` one first pulls the two Levi elements back along the
coordinate permutation. The preceding lemma relates these pullbacks by the
original twist. Applying the intertwining identity for $A$ and the action formula
for `FiniteTensor.reindexEquiv` proves the claim.

## The induced action

Suppose $\theta$ satisfies `Matches` on cuts. In `Matches.at_shape` the cuts of
$B$ are stable by `RowOrbits.reverse_cuts`, so the parabolic, the Levi, the
radical and the parabolic half modulus are preserved. To check the compatibility
of Levi projection, write a parabolic element as its unipotent part times its
embedded Levi part. Applying $\theta$ preserves membership in both subgroups.
Projecting the image of the unipotent part to the Levi gives the identity, which
identifies the new Levi part with the image of the old one.

For any smooth Levi representation with an intertwining operator $A$ as above,
`Matches.lift_induced` packages these identities as an `InductionTransport.Change`.
Its pullback $S$ on normalized induction satisfies
$(S f)(\theta g)=A(f(g))$ by cancellation of $\theta^{-1}\theta$ in the group
argument. This supplies the evaluation at the identity used for Whittaker
normalization, in either order of the tensor factors.
