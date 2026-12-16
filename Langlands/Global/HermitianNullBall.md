# The null frame product covers neighborhoods

`frameNullBall` regards the null stabilizer parameters of
`HermitianBallSections` as elements of the subgroup fixing $(0,1,0)$.
For a symmetric invertible coefficient the homeomorphism of
`HermitianNullTopology` with correction scalar $1/2$ takes this family to
\[
 (r,p,s)\longmapsto (u(r),p,w(s)).
\]
Indeed, the first column gives the multiplier $u(r)$, the last column has
first coordinate $p$, and the skew correction cancels the quadratic term
in its middle coordinate. This is `frameNullBall_coordinates`.

Suppose the skew map $w$ comes from a linear equivalence with the skew
subspace, the line family satisfies `IsFrameLineVariation`, and it maps the
neighborhood filter at zero to the neighborhood filter at one. By the product
formula for neighborhood filters the stabilizer family covers neighborhoods
at the identity. `frameNullBall_nhds` takes inverses in the subgroup and
passes to the relative filter in the ambient group.

For any fixed translation $t$, assume the translated null section evaluated
at the middle vector covers neighborhoods relative to a set containing the
orbit. Then `frameNullProduct_nhds` gives neighborhood coverage for the full
product in inverse action coordinates. Two isometries with the same inverse
image of the middle vector differ by a left stabilizer factor. This verifies
the fiber condition in `map_nhds_orbitProduct` from `OrbitProductChart`.
