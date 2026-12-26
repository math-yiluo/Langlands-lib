# Joint splitting field of the diagonal lift

Take a `GenericLift` in the chart at `true`, with quotient and cover
function fields $F$ and $E$ and a compatible overfield $L$. Let $H$ be
the intersection of two kernels in $\operatorname{Gal}(L/F)$, that of
the corrected lattice action and that of the full deck projection.
`GenericLift.splittingField` is the intermediate field $T=L^H$.

The deck kernel fixes the image of $E$ by `mem_ker_deckProj`, so the
given embedding restricts to `splitCover` from $E$ to $T$ over $F$.
The lattice kernel fixes every evaluation by equivariance of the generic
toral vector. Restricting its codomain to $T$ gives `splitVector`.
This vector remains regular since its image in $L$ is the original vector.

Assume now that $L/F$ is Galois. Normality of $H$ makes $T/F$ Galois.
When the ambient Weyl order is invertible in the constant field,
`DiagonalOpenKernel` makes both kernels open. Their intersection is
open and therefore closed. Infinite Galois correspondence identifies the
fixing subgroup of $T$ with $H$, and openness gives `splittingField_finite`.

Under the same hypotheses, restriction onto $\operatorname{Gal}(T/F)$ is
surjective and its kernel $H$ lies in the lattice kernel. Thus
`MonoidHom.liftOfSurjective` factors the corrected action through this
finite Galois group. `splitAction_restrict` recovers the initial action
on composing with restriction. To verify `splitAction_evaluate`, lift an
automorphism to $L$ and compare both sides there, using compatibility of
restriction with the field inclusion and equivariance of the original vector.
