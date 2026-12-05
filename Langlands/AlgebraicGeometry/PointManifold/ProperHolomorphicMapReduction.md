# Holomorphic maps between smooth proper complex schemes: reduction to Chow's theorem

Module `Langlands.AlgebraicGeometry.PointManifold.ProperHolomorphicMapReduction`,
namespace `Langlands.AlgebraicGeometry.PointManifold`. Complex points
`RationalPoint ℂ X` carry the topology `rationalSchemeTopology` (a local
instance). A scheme smooth of relative dimension `n` over `Spec ℂ` carries the
analytic atlas `smoothSchemePointCharts`, modelled on `Fin n → ℂ`.

## Main declaration

`properHolomorphicMapAlgebraicity_of_compactImmersion` is the implication

```text
CompactImmersionZariskiClosedStatement → ProperHolomorphicMapAlgebraicityStatement
```

The hypothesis (module
`Langlands.AlgebraicGeometry.PointManifold.CompactImmersionStatement`) is Chow's
theorem for compact immersed submanifolds. Let `T` be smooth, separated and
quasi-compact over `Spec ℂ`, and let `s` be an injective holomorphic immersion of a
compact complex manifold into the complex points of `T`. Then the image of `s` is
the set of complex points of a Zariski-closed subset of `T`. The conclusion
(module `Langlands.AlgebraicGeometry.PointManifold.ProperHolomorphicMapStatement`)
is GAGA for morphisms. For `X`, `Y` smooth and proper over `Spec ℂ`, every
holomorphic map `f` from the complex points of `X` to those of `Y` is induced by a
morphism `g : X ⟶ Y` over `Spec ℂ`: `p ≫ g = f p` for all complex points `p`. The
module proves the implication and proves neither proposition.

## Definition

`graphPoint f : RationalPoint ℂ X → RationalPoint ℂ (X ⊗ Y)` is the graph map
`p ↦ lift p (f p)` of a map `f` from the complex points of `X` to those of `Y`,
with values in the complex points of the product `X ⊗ Y` (the categorical product
over `Spec ℂ`). `graphPoint_fst` records that it is a section of the first
projection: `graphPoint f p ≫ fst X Y = p` (`lift_fst`).

## Auxiliary declarations

- `compactSpace_rationalPoint_complex X`: the complex points of a proper scheme
  over `Spec ℂ` form a compact space. The Library's
  `localFieldProperPointProperties_proof` gives compactness of the `ℂ`-valued
  points `RingPoint ℂ X ℂ` with `schemePointTopology` (`ℂ` is not discrete,
  being connected and nontrivial). `rationalSchemePointHomeomorph` transfers it.
- `isProper_tensor_hom`: the product `X ⊗ Y` of proper schemes over `Spec ℂ` is
  proper over `Spec ℂ`. The projection `fst X Y` is a base change of
  `Y ⟶ Spec ℂ` (`Over.isPullback_of_binaryFan_isLimit`), so it is proper, and the
  structure morphism of `X ⊗ Y` is `fst X Y` followed by that of `X`.
- `contMDiff_graph hX hY f hf`: if `f` is analytic, so is the graph map
  `graphPoint f` into the complex points of `X ⊗ Y`. The product carries the
  atlas of `smoothOfRelativeDimension_tensor hX hY`, of dimension `n + m`. The map
  `graphPoint f` is `p ↦ (p, f p)` followed by the pairing `(p, q) ↦ lift p q`, which is analytic
  by `contMDiff_rationalPointPair`.
- `injective_mfderiv_graph hX hY f hf x`: the differential of the graph map at
  `x` is injective. Composing the graph map with the projection `q ↦ q ≫ fst X Y`,
  which is analytic by `contMDiff_rationalSchemePointsMap`, gives the identity
  (`graphPoint_fst`). By the chain rule (`mfderiv_comp_apply`, `mfderiv_id`), the
  differential of the projection is a left inverse of the differential of the
  graph map.

## Proof of the main declaration

Let `X`, `Y` be smooth of relative dimensions `n`, `m` and proper, and let `f` be
analytic. Apply the hypothesis to `T = X ⊗ Y`, which is smooth of relative
dimension `n + m` and proper (`isProper_tensor_hom`), hence separated and
quasi-compact. Take `M` the complex points of `X`, with
`smoothSchemePointCharts hX`; it is an analytic manifold
(`smoothSchemePointIsManifold`) and compact
(`compactSpace_rationalPoint_complex`). Take `s` the graph map
`graphPoint f`. It is analytic (`contMDiff_graph`), injective (compose with
`fst X Y` and use `graphPoint_fst`) and an immersion (`injective_mfderiv_graph`). The
hypothesis gives a closed set `C` of the underlying space of `X ⊗ Y` whose complex
points are exactly those of the form `lift p (f p)`. The closed graph theorem
`Langlands.AlgebraicGeometry.exists_hom_of_isClosed_graph` (module
`Langlands.AlgebraicGeometry.ClosedGraphMorphism`, with `K = ℂ`, `X` smooth by
`SmoothOfRelativeDimension.smooth`, `Y` proper) then gives `g`.

## Provenance

The deduction is J.-P. Serre, *Géométrie algébrique et géométrie analytique*,
Ann. Inst. Fourier 6 (1956), §19, Proposition 15 (printed pp. 29-30; literature
ID `serre-1956-gaga`, SHA-256
`9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`; printed page
`p` is PDF page `p + 1`). The graph of a holomorphic map from a compact algebraic
variety `X` to an algebraic variety `Y` is a compact analytic subset of `X × Y`.
By Proposition 14 it is algebraic, and by Proposition 8 the map is regular. Here
the graph is presented as the image of the injective immersion `p ↦ (p, f p)`,
the form of the hypothesis. Proposition 8 is replaced by the algebraic closed
graph theorem `exists_hom_of_isClosed_graph`, which uses that `X` is smooth and
`Y` proper.
