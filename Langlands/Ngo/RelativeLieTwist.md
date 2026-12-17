# Lie schemes of twisted groups

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.3.3, p. 11, passes from the pinned group to its quasi-split twist and the corresponding Lie algebra. The compatibility of the Lie scheme with twisting follows directly from the functor of points. It applies here to any group scheme equipped with a twist by a discrete group and with relative Lie schemes on both sides.

Let $B$ be a twist of $G$ by a right torsor $\rho$ with action $a$. Write $V$ and $W$ for relative Lie schemes of $G$ and the twisted group. A frame $s$ over $T$ restricts along the projection $T[\epsilon]\to T$. The group chart for that restricted frame is a multiplicative equivalence. Naturality at the zero section and preservation and reflection of the identity make it an equivalence on the kernels of reduction. This is `TwistedGroup.kernelChart`.

`lieChart` composes this equivalence with the point descriptions for $V$ and $W$. Its evaluation on the thickening is `lieChart_spec`. The proof of `lieChart_natural` uses commutation of the projection with the induced map on thickenings. `lieChart_adjoint` writes both adjoint actions as conjugation after pulling the group point to the thickening and applies multiplicativity and naturality.

`lieIso` takes the relative vector comparison for a group automorphism. The point formula `lieIso_spec` detects the identity and composition on the universal Lie point, giving a left action `lieAction`. Restricting a frame translated by a constant element of the acting group translates its restriction by the same element. Thus the original change of frame law, applied on the thickening, gives the required law for `lieChart` under `lieAction`. `lieTwist` packages the result as a `TwistedSpace` whose underlying scheme is $W$ itself.
