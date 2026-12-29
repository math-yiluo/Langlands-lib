# Frobenius descent of group and Lie points over the unramified completion

Let $G$ be an affine group scheme locally of finite type over a field $F$.
For an extension $K/F$, `RationalLie.extend_smul` compares scalar extension
of the Lie algebra with extension of group elements. In the coefficient
realization of the base change, the group map is extension of affine points
and the Lie map is extension of Lie kernels. Naturality of the adjoint action
then gives equivariance. Injectivity of the coefficient map on Lie kernels
and the base change equivalence give `RationalLie.extend_injective`.

Suppose the fixed elements of an automorphism $\sigma$ of $K/F$ belong to
the image of $F$. Then `RationalLie.extend_range` identifies the fixed
vectors of the semilinear conjugation with the image of scalar extension.
The argument adapts the finite coordinates of `GroupScheme.Lie.GaloisFixedDescent`
to a single automorphism. Pass to the coefficient Lie kernel over $K$.
Naturality makes each coordinate of a fixed vector a fixed scalar. Choose
its preimage in $F$ and apply the inverse coordinate map over $F$. Naturality
for $F\to K$ shows that this vector extends to the given vector. Conversely,
`RationalLie.conjugate_extend` fixes every extended vector.

Now suppose $F$ is a nonarchimedean local field. For a lift of geometric
residue Frobenius, let $\sigma$ be its induced automorphism on the completion
of the maximal unramified extension. `Ngo.Counting.completedPoints` supplies
the Frobenius lift condition, and `Ngo.Counting.completedFixed` gives the
fixed scalar criterion. This proves `CompletedLie.fixed_iff` and the
bijection `CompletedLie.equiv` with the fixed Lie vectors.

For group elements, `CompletedLie.group_fixed_iff` passes through the
coefficient equivalence for rational points. The fixed point comparison of
`Ngo.Counting.completedPoints` identifies a fixed completed point with a
Galois-fixed point over the separable closure. Algebraic point descent
produces a point over $F$, and the comparison respects its extension to both
fields. The converse follows from conjugation invariance of extended affine
points.
