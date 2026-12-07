# Morphisms between analytified vector bundles on proper complex schemes are algebraic

Module `Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraization`, namespace
`Langlands.Cohomology.ArtinComparison`. The module states the proposition
`ProperAnalyticLocallyFreeHomAlgebraizationStatement` and does not prove it. It imports
`Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules`.

## Statement

Let `R` be a scheme over `Spec ℂ`, written as an object of `Over (Spec (.of ℂ))`, whose
structure morphism is smooth and proper (`Smooth R.hom`, `IsProper R.hom`). Let `E` and `E'` be
sheaves of modules on the scheme `R.left` (objects of `R.left.Modules`) that are finite locally
free (`IsFiniteLocallyFreeModule`: each point has an open neighborhood on which the module is
isomorphic to a free sheaf of finite rank).

Then every morphism `ψ : (complexModuleAnalytification R).obj E ⟶
(complexModuleAnalytification R).obj E'` of sheaves of modules over the holomorphic functions
`complexHolomorphicRings R` is of the form `(complexModuleAnalytification R).map φ` for some
morphism `φ : E ⟶ E'` of sheaves of modules on `R.left`.

`complexModuleAnalytification R` (module
`Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification`) is Mathlib's pullback
`SheafOfModules.pullback` along the ring map `complexAnalytificationRingMap R`; it is the
analytification `F ↦ F^an` of SGA 1, Exposé XII, 1.3. The proposition says that this functor is
full on finite locally free modules: holomorphic morphisms between the holomorphic vector
bundles attached to algebraic vector bundles on `R` are algebraic. Faithfulness, the uniqueness
of `φ`, is not part of the proposition.

## Relation to the source

A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
recomposed edition arXiv:math/0206203v2; literature ID `sga1-arxiv-math-0206203v2`, SHA-256
`8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`. Printed page `p` of
Exposé XII is PDF page `p + 16`.

- Théorème 4.4 (printed p. 249, PDF p. 265): for a proper `ℂ`-scheme `X`, analytification is
  an equivalence from coherent `O_X`-modules to coherent `O_{X^an}`-modules. Part 1) of the
  proof (printed pp. 249–250) shows that the functor is fully faithful: for coherent `F` and
  `G`, the map `Hom_{O_X}(F, G) → Hom_{O_{X^an}}(F^an, G^an)` is the map on global sections
  `H^0(X, Hom(F, G)) → H^0(X^an, Hom(F, G)^an)`, which is bijective by Corollaire 4.3 (printed
  p. 249), the comparison of cohomology for proper `X`.
- For finite locally free `F = E` and `G = E'`, the sheaf `Hom(E, E')` is again finite locally
  free, and its analytification is `Hom(E^an, E'^an)`. Fullness of analytification is then the
  statement that holomorphic global sections of the analytification of an algebraic vector
  bundle are algebraic. In terms of a trivializing cover `U_a` with regular transition
  matrices `g_ab` of `E` and `g'_ab` of `E'`, a morphism is a family of matrices transforming by
  the tensor product of the cocycles `g'_ab` and the inverse transposes of `g_ab`; this is the
  form stated by `ProperAlgebraicCocycleSectionsStatement` in
  `Langlands.Cohomology.ArtinComparison.ProperGAGAFrames`.

J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956);
literature ID `serre-1956-gaga`, SHA-256
`9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`. Printed page `p` is PDF
page `p + 1`. n° 12, Théorème 2 (printed p. 19) is the projective case: for coherent algebraic
sheaves `F` and `G` on a projective variety `X`, every analytic homomorphism `F^h → G^h` comes
from a unique algebraic homomorphism `F → G`.

The proposition is the case of finite locally free modules on a smooth proper scheme. The
smoothness hypothesis matches the scope of the Library's holomorphic functions:
`complexHolomorphicSheaf R` consists of scalar holomorphic functions on complex points, which
describes the analytic structure sheaf of a smooth scheme.
