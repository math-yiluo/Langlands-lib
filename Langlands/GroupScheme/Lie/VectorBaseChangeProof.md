# Equivariant base change of the affine Lie scheme

`Langlands.GroupScheme.Lie.vectorBaseChange_spec` proves
`VectorBaseChangeStatement`. For a commutative ring map $k\to K$, write
$b:\operatorname{Spec} K\to\operatorname{Spec} k$ for the induced morphism.
For any affine group scheme $G$ over $\operatorname{Spec} k$,
`vectorBaseChangeIso k K G` is the isomorphism
$$
\operatorname{Lie}(G_K)\simeq b^*\operatorname{Lie}(G)
$$
over $\operatorname{Spec} K$. Here the Lie scheme is the spectrum of the
symmetric algebra of the identity cotangent module. The argument works
without smoothness, finiteness or flatness assumptions.

## Construction and characterization

This is an internal consequence of the point description in `Lie.VectorScheme`
and the natural linear comparison of actual dual-number kernels in
`Lie.BaseChange`. For each tower $k\to K\to A$, let $L_A$ denote
`kernelBaseChangeLinearEquiv k K G A`. The map $L_A$ projects the point of
$G_K$ over the dual numbers of $A$ onto $G$.

Choose an affine presentation $i:\operatorname{Spec} B\simeq
\operatorname{Lie}(G_K)$ over $K$. Let $v$ be the tangent vector corresponding
to $i$ under `vectorPoints`. The vector $L_B(v)$ gives a point of
$\operatorname{Lie}(G)$ on the same spectrum over $k$. The pullback
adjunction turns it into a point of $b^*\operatorname{Lie}(G)$ over $K$.
Precomposing with $i^{-1}$ gives the comparison morphism.

By full faithfulness of `algSpec`, every vector $x$ over $A$ arises from $v$
by a $K$-algebra map $B\to A$. Naturality of `vectorPoints` and
`kernelBaseChangeLinearEquiv_naturality` therefore identify the projection
of the image of $x$ with the point of $L_A(x)$. The isomorphism
`affineBaseTestIso` accounts for the structure map of the test spectrum
over $k$. The formula makes the comparison bijective on all affine tests.
Since both schemes are affine, surjectivity on an affine presentation of
the target gives a right inverse, and injectivity on a presentation of the
source makes it a left inverse.

`vectorBaseChangeIso_spec` records `IsVectorBaseChange`, and
`vectorBaseChangeIso_fst` is the underlying scheme projection formula.
`IsVectorBaseChange.homEquiv` expresses it in the slice over
$\operatorname{Spec} k$. This determines the isomorphism uniquely by the
adjunction and `AffinePoints.over_hom_ext`, yielding `vectorBaseChangeIso_unique`.

## Scaling and the adjoint action

`vectorBaseChangeIso_scale` follows on affine tests from
[`vectorPoints_vectorScale`](VectorMapProof.md) and $A$-linearity of $L_A$. The
scalar obtained from $c\in k$ through $K$ agrees with its image in $A$.

For any two actions satisfying `RepresentsAdjoint`,
[`pullAction_apply`](RelativeVectorBaseChangeProof.md)
projects the pullback action to the action of the projected group point.
The required square on affine tests then follows from
`kernelBaseChangeLinearEquiv_adjoint`. By naturality of both actions,
precomposing the square on an arbitrary test scheme with any affine point
reduces it to this calculation. `AffinePoints.over_hom_ext` proves equality
on that scheme. This gives `IsVectorBaseChange.equivariant` and, for the
adjoint actions of any two `VectorActions` packages,
`vectorBaseChangeIso_equivariant`.
