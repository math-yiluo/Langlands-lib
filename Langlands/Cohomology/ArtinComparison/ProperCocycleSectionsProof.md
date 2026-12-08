# Proper GAGA for global sections of algebraic vector bundles

This module proves `ProperAlgebraicCocycleSectionsStatement`, stated in
`Langlands.Cohomology.ArtinComparison.ProperGAGAFrames`:

- `properAlgebraicCocycleSections : ProperAlgebraicCocycleSectionsStatement`.

The statement says: let `R` be smooth and proper over `Spec ℂ`, covered by
Zariski opens `U a` (any index type), with matrices `g a b` of regular
functions on `U a ⊓ U b`, indexed by finite types `κ a`, forming a regular
matrix cocycle (`IsRegularMatrixCocycle`). Then every family of holomorphic
coordinate vectors `v a` on the complex points of `U a` that satisfies
`v a = g a b * v b` on the complex points of `U a ⊓ U b`
(`IsHolomorphicCocycleSection`) is the analytification of a family of regular
functions `w a k` on `U a`. In other words, a holomorphic section of the
algebraic vector bundle defined by the cocycle `g` is algebraic. The ranks
`κ a` may differ between cover members, so bundles of non-constant rank on
disconnected schemes are included.

## Proof

The proof is a single application of two theorems of the Library:

- `properAlgebraicCocycleSections_of_compactImmersion` (module
  `Langlands.Cohomology.ArtinComparison.ProperCocycleSectionsReduction`)
  derives `ProperAlgebraicCocycleSectionsStatement` from
  `CompactImmersionZariskiClosedStatement`. It treats each connected component
  of `R` by Serre's graph method. Such a component is integral, proper, and
  smooth of pure relative dimension `n` over `Spec ℂ` for some `n`. Any two
  nonempty opens of it meet, so the cocycle has the same rank `r` on all its
  nonempty cover members, and the total space of the affine cocycle bundle over
  the component is smooth of pure relative dimension `N = n + r`
  (`smoothOfRelativeDimension_totalOver`, which writes it as `r + n`). This
  total space is also separated and quasi-compact over `Spec ℂ`: its projection
  to the component is affine and the component is proper. The holomorphic
  section gives an injective holomorphic immersion of the compact manifold of
  complex points of the component into the complex points of the total space.
  Its image is therefore Zariski closed, and
  `exists_algebraic_section_of_compactImmersion` (module
  `Langlands.AlgebraicGeometry.PointManifold.ProperHolomorphicSection`)
  identifies this closed subset with the component by the projection, which
  yields an algebraic section of the bundle and so regular coordinates. The regular
  coordinate functions found on the components are glued over the disjoint
  cover by components.
- `Langlands.AlgebraicGeometry.PointManifold.compactImmersionZariskiClosed`
  (module `Langlands.AlgebraicGeometry.PointManifold.CompactImmersionZariskiClosed`)
  proves `CompactImmersionZariskiClosedStatement`, Chow's theorem for compact
  immersed manifolds: let `T` be a separated, quasi-compact scheme over
  `Spec ℂ` that is smooth of pure relative dimension `N`
  (`SmoothOfRelativeDimension N`), with the analytic atlas
  `smoothSchemePointCharts` modelled on `ℂ^N` on its complex points. Then the
  image of an injective holomorphic immersion of a compact complex manifold
  into the complex points of `T` is the set of complex points of a
  Zariski-closed subset of `T`. The pure dimension is needed in this form of
  the statement because the atlas, and with it the notion of holomorphic map,
  is defined from it. The first bullet applies the statement to the total
  space over a component, with `N = n + r`.

The theorem `properAlgebraicCocycleSections` is the first applied to the
second.

## Provenance

The statement is the comparison of global sections of an algebraic vector
bundle on a proper complex scheme with those of its analytification, the case
of degree zero and locally free sheaves of SGA 1, Exposé XII, Corollaire 4.3
(A. Grothendieck, *Revêtements étales et groupe fondamental*, SGA 1,
arXiv:math/0206203v2, printed p. 249). The proof route follows J.-P. Serre,
*Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
Section 19, Propositions 14 and 15, where algebraicity of holomorphic maps and
sections on complete varieties is derived from Chow's theorem by considering
graphs.
