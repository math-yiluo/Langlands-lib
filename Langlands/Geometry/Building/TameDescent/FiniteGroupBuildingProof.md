# The building of the fixed points of a finite group over \(K\): proof

`Langlands.Geometry.Building.finiteGroupBuilding` proves
`Langlands.Geometry.Building.FiniteGroupBuildingStatement.{u}`, with no
premise, at an arbitrary universe `u`. The statement and its relation to the
source are explained in `FiniteGroupBuilding.md`. In short: let \(F\) be a
nonarchimedean local field and \(K\) = `inertiaFixedField F`, and let a finite
group \(\Theta\), of order prime to the residue characteristic, act on a
connected reductive group \(H\) over \(K\). Let \(G\) be a connected reductive
open subgroup of the represented fixed-point group, such that every split
central torus of \(G\) stays central in \(H\). Then for all building data of
\(G\) and \(H\) over \(K\) and every action \(\rho\) of \(\Theta\) on the
reduced building of \(H\) by chart isomorphisms along \(\theta\), there is a
map \(\iota : B(G) \to B(H)\) with:

- the properties of `MaximalUnramified.IsFixedPointEmbedding`: injective,
  equivariant, with image the \(\Theta\)-fixed points, and affine on
  apartments as in the apartment clause;
- the pointwise parahoric equality
  `MaximalUnramified.HasZeroParahoricComparison`;
- uniqueness among maps with the properties of `IsFixedPointEmbedding`.

## The proof

The proof is the composite of four published results.

1. `thetaFixedApartment : ThetaFixedApartmentStatement.{u}` (module
   `ThetaFixedApartmentProof`). For the maximal split torus \(S\) of the
   building data of \(G\), it gives a normalizer-equivariant affine map from
   the reduced apartment of \(S\) into a translated apartment of \(H\). Its
   linear part is induced by the inclusion of \(S\) into a maximal split
   torus of \(H\). Its image is the set of points fixed by \(\Theta\) and by
   the bounded points of \(S\).
2. `thetaFixedPointTorus : ThetaFixedPointTorusStatement.{u}` (module
   `ThetaFixedPointTorusProof`). For every \(\Theta\)-fixed point \(y\) of
   \(B(H)\), some conjugate of \(S\) by a point of \(G(K)\) has bounded part
   fixing \(y\).
3. `finiteGroupBuildingExistenceReduction :
   FiniteGroupBuildingExistenceReductionStatement.{u}` (module
   `FiniteGroupBuildingExistenceReduction`) turns these two results into a
   proof of `FiniteGroupBuildingExistenceStatement.{u}`. The first gives a
   fixed apartment chart. The second shows that its \(G(K)\)-translates cover
   the fixed points. The module also proves the vertex condition of the
   chart. `IsFixedApartmentChart.exists_fixedPointEmbedding` then glues the
   translates into a single map \(\iota\) with
   `IsFixedPointEmbedding`.
4. `finiteGroupBuildingReduction : FiniteGroupBuildingReductionStatement.{u}`
   (module `FiniteGroupBuildingReduction`) derives the target from that
   existence statement and `UnramifiedZeroPointsMapStatement.{u}`. The second
   premise is `unramifiedZeroPointsMap` (module
   `Kottwitz.UnramifiedZeroPointsMapProof`): every homomorphism of groups over
   \(K\) maps \(G(K)^0\) into \(H(K)^0\). The reduction applies it to the
   inclusion \(G \to H\). Injectivity and equivariance of \(\iota\) identify
   the fixer of a point of \(B(G)\) with the preimage of the fixer of its
   image, which gives the parahoric equality. Two maps with
   `IsFixedPointEmbedding` agree on vertices, because the fixed locus of a
   vertex's parahoric subgroup is that vertex. They then agree on each closed
   facet, by affine transport of segments and the convex hull of the facet's
   vertices.

In Lean the theorem is the single term

```
finiteGroupBuildingReduction
  (finiteGroupBuildingExistenceReduction thetaFixedApartment thetaFixedPointTorus)
  unramifiedZeroPointsMap
```

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023): Theorem 12.7.1
and its proof, printed pp. 458–459 (PDF pp. 489–490); Proposition 12.2.4 and
Lemma 12.2.5, printed pp. 441–443; §12.3, printed pp. 443–445; Lemma 11.5.1
and Proposition 11.5.4, printed pp. 430–431. The authors' *Corrections and
additions* (version of 1 November 2024), Chapter 12, PDF pp. 47–48, replace
Proposition 12.4.1 and the step of the proof of Theorem 12.7.1 that passes
from vertices to facets. The Markdown pages of the four modules above give
the detailed citations for each step.
