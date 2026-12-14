# Theta unfolding from Hermitian orbit rectangles

For a rational Hermitian level $i$, `frameOrbitProjection` sends an adelic group
element $y$ to the right translate of the diagonal representative $v_i$.
`HasFrameOrbitRectangle` requires its image to be conull for the specified
measure, a measurable injective parametrization $k$ of the stabilizer by a
group with bi-invariant measure, and a finite fundamental domain of the stated
mass for the pullback of the rational group. It also requires one measurable
rectangle of positive finite group measure whose mass agrees with the product
of the stabilizer and base masses. The stabilizer can vary with $i$.

These are internal criteria derived from `IsOrbitRectangle.orbitProduct` and
`isFrameUnfolding_of_orbitProduct`. For a continuous right action by split
isometries over a division algebra with involution of the second kind,
`hasFrameOrbitProduct_of_rectangle` uses `IsNormalizedFrameFamily.finite_fiber`
and `IsNormalizedFrameFamily.measurePreserving` for the normalized product
fiber. Two points $y,z$ have the same projection precisely when $yz^{-1}$
fixes $v_i$. The rational action is inverse evaluation on diagonal vectors,
so injectivity of `frameDiagonal` identifies the image of the pulled back
subgroup with the rational stabilizer image. The rectangle formula now gives
the orbit product. With a measurable exact fundamental domain of positive
finite mass in the ambient group, `isFrameUnfolding_of_rectangles` applies this
argument at every level and unfolds the theta measure. Conullness, the volume
normalization on rectangles and the domain hypotheses remain assumptions.
