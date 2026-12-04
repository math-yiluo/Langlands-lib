# Refined covered functors as functors of the standard Levi family

Let \(\sigma\) be a central two-cocycle on \(\mathrm{GL}_r(F)\) with values in the \(n\)-th roots of unity, with a local splitting `D` (which gives the cover its topology) and `hn : (n : F) ≠ 0`. A block shape \(B\) of \(r\) has the covered Levi `leviPreimage B σ`. A root subset \(I\) of the simple roots has the covered standard Levi `kpStandardLevi σ I`, the covered Levi of `kpRootShape r I`. When `kpRootShape r I = B`, `kpShapeLeviEquiv σ D I hB` (module `CoverParabolicFunctorComparison`) identifies the two covered Levis. It is the identity on elements of the cover.

The module `RefinedCoverFirstAdjunction` relates the induction and Jacquet functors of a refinement \(S\) of \(B\) (`refinedCoveredInductionFunctor B S σ D hn` and `refinedCoveredFineJacquetFunctor B S σ D hn`, between the covered Levis of the flattened shape `B.flatten S` and of \(B\)) to `kpLeviInduction` and `kpLeviJacquet`. It does so through heterogeneous equalities, `kpLeviInduction_heq_of_rootShapes` and `kpLeviJacquet_heq_of_rootShapes`. This module turns those relations into isomorphisms of smooth representations, read through the identifications `kpShapeLeviEquiv`.

## Helpers

- `Langlands.CuspidalSupport.smoothRepPullbackReflIso`: pulling back along `ContinuousMulEquiv.refl` does not change a smooth representation (identity on the space).
- `smoothPullback_isIrreducible_iff`: pullback along a continuous group isomorphism preserves and reflects irreducibility (`isIrreducible_comp_continuousMulEquiv_iff`).

## Shapes matching root subsets

Fix root subsets \(I \subseteq K\), shapes \(C_0, B_0\) with `hC₀ : kpRootShape r I = C₀` and `hB₀ : kpRootShape r K = B₀`, and `hle : leviPreimage C₀ σ ≤ leviPreimage B₀ σ`. The functors on the left below are the Levi-in-Levi normalized functors `leviNormalizedInductionFunctor` and `leviNormalizedJacquetFunctor` for the covered parabolic `kpParabolicTriple σ D hn C₀` read inside `leviPreimage B₀ σ`.

- `kpLeviInductionIsoOfRootShapes`: for a smooth representation \(X\) of `leviPreimage C₀ σ`, the pullback along `kpShapeLeviEquiv σ D K hB₀` of the induction of \(X\) is isomorphic to `(kpLeviInduction σ D hn hIK).obj` of the pullback of \(X\) along `kpShapeLeviEquiv σ D I hC₀`.
- `kpLeviJacquetIsoOfRootShapes`: for a smooth representation \(A\) of `leviPreimage B₀ σ`, the pullback along `kpShapeLeviEquiv σ D I hC₀` of its Jacquet module is isomorphic to `(kpLeviJacquet σ D hn hIK).obj` of the pullback of \(A\) along `kpShapeLeviEquiv σ D K hB₀`.

Both proofs substitute the two shape equalities. The two functors then coincide by definition, and the remaining pullbacks along the identity are removed by `Langlands.CuspidalSupport.smoothRepPullbackReflIso`.

## Refinements

For a refinement \(S\) of \(B\) with `hC₀ : kpRootShape r I = B.flatten S` and `hB₀ : kpRootShape r K = B`, the refined functors are the functors above with \(C_0 = \)`B.flatten S`, \(B_0 = B\) and `hle = leviPreimage_flatten_le B S σ`.

- `refinedCoveredInductionKPLeviIso`: the pullback of `(refinedCoveredInductionFunctor B S σ D hn).obj X` along `kpShapeLeviEquiv σ D K hB₀` is isomorphic to `(kpLeviInduction σ D hn hIK).obj` of the pullback of \(X\) along `kpShapeLeviEquiv σ D I hC₀`.
- `refinedCoveredFineJacquetKPLeviIso`: the pullback of `(refinedCoveredFineJacquetFunctor B S σ D hn).obj A` along `kpShapeLeviEquiv σ D I hC₀` is isomorphic to `(kpLeviJacquet σ D hn hIK).obj` of the pullback of \(A\) along `kpShapeLeviEquiv σ D K hB₀`.
- `refinedCoveredInduction_isIrreducible_iff`: `(refinedCoveredInductionFunctor B S σ D hn).obj X` is irreducible if and only if `(kpLeviInduction σ D hn hIK).obj` of the pullback of \(X\) along `kpShapeLeviEquiv σ D I hC₀` is irreducible.
