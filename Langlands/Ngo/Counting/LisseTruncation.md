# Middle truncations of complexes with lisse cohomology

For the passage from transverse stalks to the graded perverse sheaves in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.2–6, the two gradings differ by the dimension of the smooth base. This module computes the shift using the middle t-structure and ordinary truncation triangles.

## Restriction

Let $j:U\hookrightarrow X$ be an open immersion with $X$ locally of finite type over a field and both spaces Noetherian. Given the middle cuts at zero, `perverseCohomology_pull_open` identifies the pullback of each perverse cohomology object with the corresponding perverse cohomology object of the pullback, as bounded constructible complexes. Both middle bounds are preserved by [open restriction](../../Geometry/Perverse/OpenRestrictionProof.md), so the [comparison for a triangulated functor preserving both bounds](../../Geometry/Perverse/GeometricTruncationProof.md) applies to the shift and the two truncations at zero.

## Smooth lisse calculation

Let $X$ be irreducible and affine, smooth of relative dimension $d$ and of finite type over a finite field with $\ell$ invertible. For $K$ bounded constructible with lisse cohomology, `ordinaryLisse` views each $H^i K$ as an arithmetic local system via the equivalence with condensed modules. `ordinaryUpper` and `ordinaryLower` lift ordinary upper and lower truncations to the bounded constructible category by [ordinary truncation stability](../../Geometry/Perverse/OrdinaryBoundsProof.md). Local freeness of the cohomology sheaves is preserved because this property is invariant under isomorphisms and holds for zero.

`ge_of_lisse` proves that an ordinary lower bound $n-r$ implies the middle lower bound $n$ for $0\le r\le d$. For $r=0$ use the general lower bound. For the induction step separate the bottom degree $q=n-r$ by an ordinary truncation triangle. A test object of middle upper bound $n-1$ shifted by $q$ has upper bound at most $d-1$. Thus [smooth orthogonality](../../Geometry/Perverse/MiddleTruncationProof.md) gives the required vanishing into the single lisse sheaf in degree $q$. Apply induction to the remaining degrees and use extension closure.

`compareLisseCut` lifts the ordinary triangle at $n-d,n+1-d$ to the bounded constructible category. Its left term satisfies the middle upper bound $n$ by the dimension estimate and its right term satisfies the middle lower bound $n+1$ by the preceding induction. Applying the corresponding middle truncations to the two arrows gives the two isomorphisms.

Finally `perverseCohomology_lisse` gives
$$
{}^p H^i(K)\simeq (H^{i-d}K)[d]
$$
as bounded constructible complexes. Apply the cut comparison twice to the shift $K[i]$, first taking the upper truncation at zero and then the lower truncation at zero. The ordinary upper truncation preserves cohomology in degree $-d$, and the ordinary lower truncation then gives the single sheaf in this degree. The shift isomorphism and the counit of the coefficient equivalence identify it with the [shifted adic realization](PerverseLisse.md) of the stated local system.
