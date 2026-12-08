# Morphisms between analytified vector bundles on proper complex schemes are algebraic

Module `Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraizationProof`, namespace
`Langlands.Cohomology.ArtinComparison`.

`properAnalyticLocallyFreeHomAlgebraization` proves
`ProperAnalyticLocallyFreeHomAlgebraizationStatement` from
[ProperLocallyFreeHomAlgebraization](ProperLocallyFreeHomAlgebraization.md). Let `R` be a
smooth proper complex scheme and let `E` and `E'` be finite locally free sheaves of modules on
`R`. Every morphism `(complexModuleAnalytification R).obj E ⟶ (complexModuleAnalytification R).obj E'`
between their analytifications is `(complexModuleAnalytification R).map φ` for some morphism
`φ : E ⟶ E'`. This is the surjectivity assertion of SGA 1, Exposé XII, Théorème 4.4(1)
(printed pp. 249–250), for finite locally free sheaves on a smooth proper complex scheme: the
analytification functor is full on these sheaves. The theorem does not assert uniqueness of
`φ`, which is the faithfulness half of Théorème 4.4(1).

## Proof

The proof composes three theorems.

- `Langlands.AlgebraicGeometry.PointManifold.compactImmersionZariskiClosed` proves
  `CompactImmersionZariskiClosedStatement`, Chow's theorem for compact immersed complex
  manifolds. Let `T` be a separated, quasi-compact complex scheme that is smooth over `ℂ` of a
  fixed relative dimension `N` (`SmoothOfRelativeDimension N T.hom`). The image of an injective
  holomorphic immersion of a compact complex manifold into the complex points of `T` is then
  the set of complex points of a Zariski-closed subset.
  [CompactImmersionZariskiClosed](../../AlgebraicGeometry/PointManifold/CompactImmersionZariskiClosed.md)
- `properAlgebraicCocycleSections_of_compactImmersion` derives
  `ProperAlgebraicCocycleSectionsStatement` from it. Holomorphic coordinate vectors that are
  compatible with a regular matrix cocycle on a Zariski cover of a smooth proper complex scheme
  consist of regular functions. The proof works on each connected component of the scheme,
  which is integral, proper and smooth of a pure relative dimension. It applies Chow's theorem
  to the graph of the section in the total space of the affine bundle of the cocycle, which is
  smooth of a fixed relative dimension, and glues the regular functions across the disjoint
  components. So the composite applies to every smooth proper complex scheme, with no
  restriction on relative dimension.
  [ProperCocycleSectionsReduction](ProperCocycleSectionsReduction.md)
- `properAnalyticLocallyFreeHomAlgebraization_of_cocycleSections` derives the target from
  `ProperAlgebraicCocycleSectionsStatement`. On the common trivializing opens of `E` and
  `E'`, the column vectorizations of the matrices of the holomorphic morphism form a
  holomorphic section of the regular cocycle `regularHomFrameChange`. The regular lifts of
  these coordinates glue to the algebraic morphism `φ`, and the analytification adjunction
  identifies its analytification with the given morphism.
  [ProperLocallyFreeHomAlgebraizationReduction](ProperLocallyFreeHomAlgebraizationReduction.md)

This follows the global-sections route of the source. SGA 1, Exposé XII, Corollaire 4.3 and
Théorème 4.4(1) (printed pp. 249–250) reduce the bijectivity of the map on morphisms, and in
particular its surjectivity, to the comparison of the global sections of the sheaf of
homomorphisms `Hom(E, E')` with those of its analytification. On a closed subvariety of
projective space, J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst.
Fourier 6 (1956), n. 12, Théorème 2 (printed p. 19), gives a unique algebraic antecedent for
each analytic homomorphism between analytifications of coherent algebraic sheaves. The Lean
proof obtains the comparison of global sections for every smooth proper complex scheme from
Chow's theorem for compact immersions, by the argument described in
[ProperCocycleSectionsReduction](ProperCocycleSectionsReduction.md).

## Sources

- A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  recomposed edition arXiv:math/0206203v2; literature ID `sga1-arxiv-math-0206203v2`, SHA-256
  `8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`. Corollaire 4.3 and
  Théorème 4.4(1), printed pp. 249–250, PDF pp. 265–266.
- J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956);
  literature ID `serre-1956-gaga`, SHA-256
  `9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`. n. 12, Théorème 2,
  printed p. 19, PDF p. 20.
