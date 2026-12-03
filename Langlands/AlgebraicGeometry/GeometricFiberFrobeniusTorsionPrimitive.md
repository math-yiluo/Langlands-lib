# Normalized Frobenius primitives of locally constant torsion functions

Let \(t\colon X\to\operatorname{Spec}k\) be a scheme over a finite field, \(p\colon\bar X\to X\)
the geometric-fibre projection, and \(s\colon X\to\bar X\) a morphism.
`Langlands.ProEtale.GeometricFiberFrobeniusTorsionPrimitive t s A` asserts that
for every locally constant \(a\colon\bar X\to A\) to an additive commutative group
whose values are killed by a common positive integer \(E\), there is a locally
constant \(b\) with \(b\circ s=0\) and \(b\circ\operatorname{Fr}-b=a\).
`exists_locallyConstant_primitive_geometricFiber` proves this when \(X\) is
quasi-compact and quasi-separated and \(s\) is a section of \(p\).

A locally constant function on the geometric fibre descends to a finite level
of degree \(P\) by `exists_isLocallyConstant_comp_geometricFiberToFiniteLevel`.
The finite-level geometric Frobenius has order dividing \(P\) because the
underlying field automorphism has order \(P\). The proof embeds the field of
this level into the degree \(EP\) extension of \(k\) and chooses a compatible
embedding of that extension into the algebraic closure. At this larger level,
the function is still \(P\)-periodic along Frobenius. The section gives a
[locally constant cyclic coordinate](FiniteLevelFrobeniusCoordinate.md) modulo
\(EP\). Summing the successive values from the section up to that coordinate
defines the primitive. The sums have period \(EP\) by
[the periodic partial sum lemma](../Algebra/PeriodicPartialSums.md), so the
successive difference is the required function even at the last coordinate.
The primitive vanishes on the section and pulls back to \(\bar X\).

A locally constant invariant function which vanishes on \(s\) is zero. It too
descends to a split finite level, where every point is a Frobenius translate of
the section at its base point. `locallyConstant_primitive_unique` applies this
to the difference of two normalized primitives.

The finite-level descent theorem and existence of extensions of specified degree
are from `WeilConjectures.WeilSheaf.CondensedModelFiniteLevelColimit` and
`WeilConjectures.ZetaSeries` at `a25955cde4f85f67bef3149a6efc3efe20c22132`.
