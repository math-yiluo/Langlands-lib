# The rank-one plane in a wall centralizer

For a normalized real triple write $E$ for the positive generator,
$F=-\theta E$ for its opposite and $H_\alpha=[E,F]$ for the coroot.
`noncompactGenerator` is $U=E+F$. For the compact generator $K=E-F$,
`bracket_split` computes $[K,Z]=-\alpha(Z)U$ on the split algebra.
The defining relations of the triple then give
$[K,H_\alpha]=-2U$ and $[K,U]=2H_\alpha$.

Suppose the parabolic pair is minimal and the reduced root has a nonzero
vector fixed by the compact Lie algebra centralizing the split part.
For a generic point of the root wall, `decompose_wall` writes any self-adjoint
element of its centralizer as a split element plus a real multiple of $U$.
Indeed `IsGenericWallPoint.decompose` gives the possible weights.
`HasCompactFixedVector.double_eq_bot` excludes the double root and
`IsFixed.spans` leaves only the lines of $E$ and $F$ outside weight zero.
Subtracting the Cartan involute and dividing by two projects the zero
component into the split algebra by `sub_cartan_mem_split_of_zero`, and
the two lines into $\mathbb R U$.

Thus `bracket_wall` places the image under $\operatorname{ad} K$ inside
$\mathbb R U + \mathbb R[K,U]$. This internal calculation identifies the
plane on which the adjoint grading can have nonzero degree.
