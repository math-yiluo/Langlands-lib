# Separating the pinned vectors by their weights

`Langlands.Ngo.partialPrincipalTorus` proves
[`PartialPrincipalTorusStatement`](PartialPrincipalTorus.md) for a split
pinning over a field \(k\). Write \(e_S=\sum_{\alpha\in S}e_\alpha\)
for the sum of the pinned vectors indexed by \(S\). Each \(e_\alpha\)
belongs to the weight space of the simple root \(\alpha\), which has
height one. The definition of `principalGrade` therefore puts each
summand and hence \(e_S\) in degree one. This includes the empty sum.

## From character equations to fixation

Let \(t\) be a torus point over a test scheme \(U\), with
\(\alpha(t)=1\) for each \(\alpha\in S\). Pull it back along any
\(\operatorname{Spec} A\to U\). The equations persist under pullback,
and `Gm.affinePointsEquiv` identifies the resulting character values
with \(1\in A^\times\). By `rootVector_mem`, the adjoint action of
the pulled-back point multiplies each extended \(e_\alpha\) by this
scalar. Both scalar extension and the adjoint action preserve sums.
Thus the extended sum is fixed, which `Lie.commute_constant_iff`
translates into the commutation required by `Lie.elementCentralizer`
on this affine test.

## Recovering the characters over the base field

By `isInternal_weightSpace_of_isSplitTorus`, the character spaces of
the split torus form an internal direct sum. The root map is injective,
so the simple roots index distinct summands. The pinning supplies a
nonzero vector in each of these spaces, proving
`pinnedVectors_linearIndependent`. This argument works even when
different characters agree on all \(k\)-points.

Suppose \(t\in T(k)\) maps into the centralizer of \(e_S\).
By `Lie.mem_elementCentralizer_adjoint_iff` its adjoint action fixes
\(e_S\), since extension along the identity of \(k\) leaves the vector
unchanged. Expanding by weights and subtracting the original sum gives
\[
 \sum_{\alpha\in S}(\alpha(t)-1)e_\alpha=0.
\]
Linear independence forces every coefficient to vanish. Equality of
the underlying scalars gives equality in \(k^\times\), and the same
affine point equivalence converts this back to \(\alpha(t)=1\) as an
equation of morphisms for each \(\alpha\in S\).
