# The root lattice condition for the geometric norm

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.6–7, p. 10, describe the pullbacks of the endoscopic roots as
orbit sums or twice orbit sums. The proof of I.1.7(1) uses their membership
in the integral span of the ambient roots. `MatrixRootsStatement` isolates
this consequence without specifying individual orbit sums.

The first assertion applies to a homomorphism of groups with split
pinnings over a field and a morphism of their pinned tori that realizes its
restriction. Each source coroot maps into the integral coroot span of the
target. The homomorphism need not take the source pinning to the target
pinning.

The second assertion uses a `MatrixNorm` over a field of characteristic
zero. Assume that the representation of the endoscopic dual has image
`D.dual` on complex points. Every endoscopic root pulls back by the norm
chart to an element of the integral span of the ambient roots. This is
`RootCentre.PullsRoots`, the condition used to restrict the norm to centers.
