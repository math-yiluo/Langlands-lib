# Projecting a dual isocrystal frame

Let $M=K[\gamma]$ and $J$ be a coefficient field acting on the fraction field of the Witt ring. For a diagonal isogeny from $B$ to the image of the projector on $X$, `DiagonalIsogeny.projected` takes a frame on $J\otimes_{\mathbb Q} A$, restricts its input to $J\otimes_{\mathbb Q} M$, and precomposes each functional with the pullback of the projection $X\to B$.

`projected_action` follows from equivariance of the projection and the right action law of the frame. When the frame also intertwines the left action, the restricted inputs are fixed by the diagonal projector because they commute with $M$. Consequently precomposing the projected evaluations with the pullback of the inclusion recovers the original evaluations on those inputs (`projected_embed`).

For a regular rational entry and an injective frame whose image spans the dual over the Witt fraction field, `projected_separates` proves that the evaluations at $1\otimes m$ detect every nonzero vector on $B$. Indeed, vanishing extends by linearity to all projected evaluations. The projection pullback lands in the fixed space, and `VirtualReference.diagonalEnd_range` sends each frame vector under the dual projector to one arising from the field. Thus all the original evaluations vanish on the pulled back vector. The span condition makes this vector zero, and `retract` recovers the starting vector.

These are linear consequences of the diagonal isogeny identities and contravariant functoriality of the rational Dieudonné realization.
