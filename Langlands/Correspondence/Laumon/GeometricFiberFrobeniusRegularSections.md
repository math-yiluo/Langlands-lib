# The invariants unit for the regular condensed module

For \(t \colon X \to \operatorname{Spec} k\) over a finite field, put
\(\Lambda = \texttt{Profinite.padicAlgClRingObj}\ \ell\) for a prime \(\ell\), and let
\(p \colon \bar X \to X\) be the geometric-fibre projection.
`Langlands.Henniart.Laumon.unitIsoLocus_geometricFiber_regular` proves that the unit of
`geometricFiberWeilLowerStarAdjunction` is an isomorphism on the regular module
`Mod.regular (condensedRingObj Λ X)`. The scheme \(X\) is arbitrary over \(k\).

On a pro-étale object \(V \to X\), `regularSectionsEquiv` identifies sections of the regular
module with locally finite continuous functions on \(V\). It uses the pinned
`condensedRingObjIsoForgetAb` and the identity of the evaluation of the resulting sheaf with
locally finite functions. Naturality of that isomorphism gives the precomposition formula for
restriction. Since it is an isomorphism of abelian sheaves, the identification preserves
subtraction.

The Cartesian square for the geometric fibre of \(V\) gives `baseChangeGeometricFiberIso`,
an isomorphism \(\bar V \cong V \times_X \bar X\). The isomorphism respects the projection to
\(V\) and intertwines the geometric Frobenius on \(\bar V\) with the map on
\(V \times_X \bar X\) induced by the geometric Frobenius on \(\bar X\).
These compatibilities follow from the two pullback projections and
`geometricFiberMap_comp_geometricGaloisFrobenius`.
Precomposition along \(\bar V \to V\) is injective by surjectivity of the projection.
For \(V\) quasi-compact and quasi-separated, its image contains every invariant section by
the [descent of locally finite functions](../../AlgebraicGeometry/GeometricFiberFrobeniusContinuousMaps.md).

The [restriction comparison](GeometricFiberFrobeniusTransport.md) identifies the unit of
\(p^* \dashv p_*\) with the projection map on sections and the transported automorphism
with Frobenius precomposition. The unit of the invariants adjunction, followed by the
invariants inclusion, is the unit of \(p^* \dashv p_*\)
(`ofCompIsoAdjunction_unit_app_invι`).
After forgetting to abelian sheaves and applying the restriction comparison, the
invariants inclusion is monic and every section in its image is fixed by the restriction action.
The unit into the invariants is therefore injective on sections. It is locally surjective by
lifting on members of an affine open cover of each test scheme, using injectivity of the
invariants inclusion on sections to identify the lift. A locally bijective morphism of abelian
sheaves is an isomorphism, and forgetting the module structure reflects isomorphisms.
