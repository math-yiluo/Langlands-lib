# The adjunction unit on a finite étale cover

`etaleUnit` gives a monomorphism in the middle perverse heart from
$A$ to $p_*p^*A$ for a finite étale surjection $p$. Étale pullback
preserves the heart. Finite pushforward preserves its upper bound by
`affineUpper`. It preserves the lower bound by adjunction since
integral pullback preserves the upper bound.

Use the adjunction unit as the morphism. If $i$ is its kernel inclusion,
the triangle identity gives $p^*i=0$. Pullback carries the short exact
sequence of $i$ and its cokernel to a short exact sequence. This follows
by applying triangulated pullback to the associated distinguished
triangle and using `heart_shortExact_iff` in the two hearts. Thus the
pullback of the kernel is zero. Every point below has a point above it,
so vanishing on stalks implies that the original kernel is zero.
