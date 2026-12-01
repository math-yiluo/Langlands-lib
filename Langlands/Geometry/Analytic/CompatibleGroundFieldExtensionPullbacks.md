# Pullbacks and points under compatible scalar extension

## Setting

Let `K` and `L` be objects of `CompleteUltrametricField.{u}`, complete
ultrametric normed fields with carrier in universe `u`, and let `e : K ⟶ L`
be an arrow, an isometric embedding of fields. The category
`K.CompatibleAnalyticCategory.{u, v}` is the localization of the compatible
atlas presentations over `K` whose ambient and chart-index universes are
`max u v`; `K.underlyingSpace` is its underlying topological space functor.
The functor `localizedExtend e` is scalar extension from this category to
`L.CompatibleAnalyticCategory.{u, v}`, and `localizedExtendProjection e` is
the natural continuous projection from the underlying space of a scalar
extension to the underlying space of the original object. The saturation
functor `localizedSaturationFunctor` sends an object or arrow to its
saturated presentation, on which the Library's quasi-étale property
`SaturatedAtlasPresentation.quasiEtale` is defined.

The first two results are in the namespace
`Langlands.Analytic.CompleteUltrametricField`, the third in
`Langlands.Analytic.SpaceOverField`.

## Scalar extension of pullback squares

`localizedExtend_isPullback_of_quasiEtale e hf h`. Let `p : P ⟶ A`,
`q : P ⟶ B`, `f : A ⟶ X`, `g : B ⟶ X` be arrows of
`K.CompatibleAnalyticCategory` with `h : IsPullback p q f g`, and suppose
`hf`: the saturation of `f` is quasi-étale. Then the scalar extensions of
`p`, `q`, `f`, `g` along `e` form a pullback square over `L`. Nothing is
assumed about `g`.

Proof. Saturation is an equivalence, so the saturated square is a pullback.
`AffinoidAtlasPresentation.GroundFieldExtension.localizedFunctor_isPullback_of_quasiEtale`
(module `GroundFieldExtensionQuasiEtalePullbacks`) shows that the scalar
extension of saturated presentations preserves it. The natural isomorphism
`localizedSaturationExtendIso e` between "saturate, then extend" and
"extend by `localizedExtend e`, then saturate" carries this to a pullback
square of the saturations of the extended arrows, and `IsPullback.of_map`
along the saturation functor over `L`, which is fully faithful, returns to
`L.CompatibleAnalyticCategory`.

## Lifting points

`exists_localizedExtendPoint e f y x h`. Let `f : Y ⟶ X` be any arrow of
`K.CompatibleAnalyticCategory`, with no further hypothesis. Let `y` be a
point of `Y` and `x` a point of the scalar extension of `X`, and suppose
`h`: the image of `y` under `f` equals the projection of `x` to `X`. Then
there is a point `z` of the scalar extension of `Y` whose projection to `Y`
is `y` and whose image under the scalar extension of `f` is `x`. In other
words, the scalar extension of `Y` maps onto the set of compatible pairs of
points of `Y` and of the scalar extension of `X`.

Proof. The arrows `f` with this property form a morphism property
`liftsPoints e` (private), stable under composition. It contains the
inverse of every isomorphism: for `i : Y ≅ X` the point
`(localizedExtend e)(i)(x)` lifts a compatible pair for `i⁻¹`, by naturality
of the projection. It contains the image of every morphism `g` of compatible
atlas presentations under the localization functor. For such a morphism,
choose a chart of the source atlas through `y` and a chart of the target
atlas containing its image. The extended target chart is the full preimage
of the target chart under the projection, so it contains `x`. Injectivity
of the target chart identifies the two chart points over `K`, and
`PresentedAffinoidAlgebra.GroundFieldExtension.exists_spectrumPoint`
(module `Langlands.Geometry.Analytic.GeneralizedAffinoid.GroundFieldExtensionPoints`)
lifts the pair to the extended source chart. This is the
private lemma `exists_chartwisePoint`. By
`Localization.Construction.morphismProperty_eq_top'`, a property of arrows
of a localization that is stable under composition and contains the images
of all arrows and the inverses of the inverted ones holds for all arrows.

`AffinoidAtlasPresentation.GroundFieldExtension.exists_localizedPoint`
(module `LocalizedGroundFieldExtensionPoints`) is the same statement for the
scalar extension functor `localizedFunctor K L` on saturated presentations
and its projection `pointProjection`; the present theorem states it for
`localizedExtend` and `localizedExtendProjection`, the functor and
projection from which `SpaceOverField` is built.

## Fixed-field pullbacks among spaces with varying fields

`SpaceOverField` is the CoGrothendieck construction of the pseudofunctor
`scalarExtensionPseudofunctor`, whose fibre over a field `K` is
`K.CompatibleAnalyticCategory` and whose reindexing functors are the
functors `localizedExtend`. An arrow of `SpaceOverField` from a space over
`L` to a space `X` over `K` is an embedding `K ⟶ L` together with an arrow
over `L` to the scalar extension of `X`.

`SpaceOverField.fibreInclusion_isPullback_of_quasiEtale hf h`. Under the
hypotheses of `localizedExtend_isPullback_of_quasiEtale` (a pullback square
`h` over one field `K` with `hf`: the saturation of `f` is quasi-étale), the
image of the square under the fibre inclusion
`Pseudofunctor.CoGrothendieck.ι scalarExtensionPseudofunctor (op K)` is a
pullback square in `SpaceOverField.{u, v}`.

Proof. By `Langlands.CategoryTheory.CoGrothendieck.isPullback_ι_map` it
suffices that every reindexing functor carries the square to a pullback
square. The reindexing functor of an embedding `s` is `localizedExtend s`,
and `localizedExtend_isPullback_of_quasiEtale` applies.

## Sources

Berkovich, *Étale cohomology for non-Archimedean analytic spaces*, Publ.
Math. IHÉS 78 (1993), §1.4: Proposition 1.4.1, printed p. 29 with its
continuation on p. 30 (PDF pp. 26–27), constructs fibre products of
analytic spaces, and the following paragraph on printed p. 30 introduces
the ground field extension functor and its compact projection. These pages
do not state that ground field extension preserves fibre products. The
preservation of a pullback square with a quasi-étale leg proved here is
derived by applying
`AffinoidAtlasPresentation.GroundFieldExtension.localizedFunctor_isPullback_of_quasiEtale`
to the saturated square and transporting the result across
`localizedSaturationExtendIso`, as described above. The point lifting and
the fibre-inclusion pullbacks are likewise derived from the Library results
named above. Literature ID
`berkovich-1993-etale-cohomology`, SHA-256
`06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`.

For quasi-étale morphisms: Berkovich, *Vanishing cycles for formal
schemes*, Invent. Math. 115 (1994), §3, printed pp. 543–544 (PDF pp. 5–6).
Literature ID `berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
