# Normalization of a plane stabilizer measure

`IsFrameAdjoint.planeMass` evaluates the image of a product of two line
measures on a fundamental domain for the rational plane stabilizer. The
map to the stabilizer is the topological group isomorphism `linePlaneEquiv`.

Given a basis of the original real skew space of dimension $n$,
`HasLineBallNormalization` asks that the real line measure of the image of
a small open ball of radius $r$ in the associated exponential coordinates
be finite for all sufficiently small positive radii and, after division
by $r^n$, tend to $2^n$. This is the normalization by the volume of the
coordinate cube.

`exists_normalizedPlaneMass` starts with a product Haar measure on the
similitude slice, real trace density of scale $c$, and Weil measures for
the open multiplier map. It produces a real Haar measure with the stated
ball asymptotic and a finite adelic Haar measure satisfying
`HasFrameLineNormalization` for the same basis and multiplier mass. The
kernel quotient mass is $c$ times their `planeMass`.

The proof takes the finite factor from `exists_frameLineFactorization`
and the real factor from `IsFrameLineTwist.exists_lineHaar`. By
`frameLineProduct_eq_smul`, multiplying the finite factor by the square
root of the absolute trace Gram determinant leaves only the common scale
$c$ outside the product. `kernel_plane_mass` then transports this identity
to the plane quotient. No finiteness hypothesis on that quotient is used.
