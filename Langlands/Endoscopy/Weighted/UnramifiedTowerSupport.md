# Points and Lie lattices along an unramified tower

For the exceptional-root calculation of Halleck-Dubé, Lemma 16.21,
pp. 159–160, the diagonalizer and a variable group element over the
maximal unramified field must be compared at the same finite splitting
stage. These are auxiliary base change results for that comparison.

For intermediate fields $E\subseteq K$ of a chosen separable closure,
`GeometricLie.pointAlong` extends points of a base-changed group by
applying the field inclusion to their coefficients. Composition of
coefficient maps shows that their geometric images agree. Injectivity
of the geometric comparison then gives naturality for group morphisms.

Write $L$ for the inertia fixed field. For a smooth integral model of
an affine group locally of finite type, `RationalLie.towerImage_unramified_iff`
identifies membership in the Lie lattice over the integers of $L$ with
membership of the geometric image in the geometric lattice. The
implication from geometric membership uses `mem_unramifiedLattice_of_image`.
For the converse, smooth scalar extension presents an integral tangent
vector as the image of a tensor. Induction reduces to a pure tensor.
Compatibility of the Lie map with base change and semilinearity of
`towerImage` give an integral scalar times the extension of an integral
tangent vector. Such products and their sums lie in the geometric lattice.

`LocalLevi.ToralModel.exists_pair_stage` starts with any finite unramified
stage and two Levi points over $L$. Take the compositum with a splitting
stage and a stage covering the pinning quotient. This compositum lies in
$L$ and is unramified. Enlarge it twice using `towerPoint_finite` and
extend the first point by `pointAlong`. The resulting stage contains the
original one, covers the quotient, splits the torus and realizes both
geometric points.
