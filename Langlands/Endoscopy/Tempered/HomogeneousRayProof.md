# Covering the dilated fibers and computing the determinant

`Langlands.Endoscopy.Tempered.homogeneousRay` proves `HomogeneousRayStatement`.

The powers of $s^2$ tend to zero. By continuity the invariants of every
such dilated sequence tend to $\chi(0)$. At a point admitting a compensating
group element, invariance and scalar compatibility imply by induction that
these invariants are constant. Uniqueness of the limit gives $\chi(x)=\chi(0)$.

Use any one member of the family to define the common invariant at step
$n$. Equality for the other members follows by scalar compatibility. To
cover this fiber multiply a point in it by $s^{-2n}$, use the assumed orbit
cover, then multiply back by $s^{2n}$.

Use the diagonal linear equivalence with entries $(s^{2n})^{k_j}$, whose
inverse uses the reciprocal entries. Frame homogeneity and equivariance
give the change of coordinates. In the standard basis its determinant is
the product of these entries. Each entry has norm at most one, so the
operator preserves every open ball about zero in the supremum norm.
