# Proof of the comparison at a fixed point

`pointNorm` proves `PointNormStatement`. Fix the pinned source origin $e$
of $N$, which belongs to the pinned fibre by `CentralFibre.fibre_iff`.
Surjectivity of the contracted-product chart for its class writes the
chosen point as $x=[g,\bar e]$. The target pinning supplies geometric
smoothness. By `endoscopicTwist`, $x$ gives an automorphism $\beta$ over
the ground field that becomes $\operatorname{Int}(g)$ after scalar
extension. Hence $g^{-1}$ has identity adjoint in the new chart.

`rechart` retains the original torus data. Its Weyl compatibility is the
original hypothesis since this condition uses only the target torus,
source origin and source action. The finite geometric outer order
hypothesis lets `SimultaneousTransfer.normDet` descend the nonzero moving
determinant. Together these fields give the required `NormData`.

The contracted-product image and its independence of the source origin
are unchanged when the target chart changes. Apply `SpaceNorm.identify`
to the new chart. Its identifying equivalence sends $(bg)g^{-1}$ to
$[bg,\bar e]$, the left translate $b x$. Its class image formula therefore
gives the comparison at every geometric $b$. This is the chart expression
of the correspondence of Mœglin and Waldspurger, vol. 1, I.1.7–8.

On any rational restriction the left translate of $x$ extends to the
translate by the extended group element. Replacing coefficient extension
by the equivalent pullback of points in the definitions of `Related` and
`Strong` gives both rational conclusions. Finally the equivariant left
chart of `AtPoint` transports Galois equivariance of the product image to
the new class image.
