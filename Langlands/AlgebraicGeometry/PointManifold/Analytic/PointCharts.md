# Regular charts at complex points of smooth schemes

The module `Langlands.AlgebraicGeometry.PointManifold.Analytic.PointCharts` packages the
Library's regular charts on affine open subschemes as coordinate maps defined on all complex
points of a scheme `X` over `ℂ`, and shows that every complex point of a smooth `X` lies in the
source of such a chart. The coordinate maps are continuous for the Library's point topology
`rationalSchemeTopology`, and are compatible with the regular `C²` families of the module
`PointManifold.Analytic.RegularC2Families`.

## Smooth morphisms of some relative dimension

`exists_affineOpen_smoothOfRelativeDimension`: for a smooth morphism of schemes `f : X ⟶ Y`
and a point `x ∈ X` there are `n` and an affine open `V ∋ x` with `V.ι ≫ f` smooth of relative
dimension `n`. Mathlib's `Smooth.exists_isStandardSmooth` gives affine opens `U ⊆ Y`, `V ⊆ X`
with `f(V) ⊆ U` and `Γ(Y, U) → Γ(X, V)` standard smooth; a standard smooth presentation has a
dimension `n`, so the ring map is standard smooth of relative dimension `n`, hence so is
`f.resLE U V`, and composing with the open immersion `U.ι` keeps the relative dimension
(`n + 0`).

## Point charts

`openOverι_cancel`: complex points of an open subscheme (`openOver ℂ X U`) are determined by
their images in `X`.

A `PointChart X d` consists of an affine open `U` of `X.left`, a Library regular chart
`chart : Analytic.RegularChart ℂ (openOver ℂ X U) d` on the points of the open subscheme, and a
point `base` of the open subscheme (used only as a default value). For such a chart `c`:

- `c.lift y` is the point of the open subscheme over a point `y` of `X` lying in `U`
  (by the Library's `exists_rationalPoint_lift`), and `c.base` otherwise; `lift_spec` and
  `lift_comp` say that lifting inverts composition with the inclusion `openOverι ℂ X U`;
- `c.source` is the set of points of `X` lying in `U` whose lift lies in the source of the
  chart's homeomorphism;
- `c.toCoord y` is the chart coordinate of the lift of `y`, and `c.ofCoord v` the image in `X`
  of the chart's inverse at `v ∈ ℂ^d`.

They are inverse to each other: `ofCoord_toCoord` on `c.source` and `toCoord_ofCoord` on the
chart target; `ofCoord_mem_source` and `toCoord_mem_target` say that they map source and target
into each other, and `lift_ofCoord` computes the lift of `c.ofCoord v`.

## Topology

- `isOpenEmbedding_openOverι`: the points of the open subscheme embed openly into the points
  of `X` (the Library's `isOpenEmbedding_rationalSchemePointMap` for the open immersion `U.ι`);
- `continuousAt_lift`: lifting is continuous at points lying in `U`, since it is a left inverse
  of this embedding near such points;
- `isOpen_source`: the source is open;
- `continuousAt_toCoord`, `continuousOn_toCoord`: chart coordinates are continuous on the
  source (the affine point topology is induced by `rationalPointEquiv`, through
  `continuous_rationalPointEquiv`);
- `continuousAt_ofCoord`, `continuousOn_ofCoord`: the inverse chart is continuous on the
  target.

## Regularity

- `regularC2At_ofCoord`: `c.ofCoord` is a regular `C²` family at every point of the chart
  target (the chart inverse on the open subscheme is regular by `regularC2At_chart_symm`,
  followed by the inclusion of the open subscheme);
- `RegularC2At.contDiffAt_toCoord`: along a regular `C²` family `y` with `y t₀ ∈ c.source`, the
  coordinates `t ↦ c.toCoord (y t)` are `C²` at `t₀`. Near `t₀` the family lies in `U`, so it
  lifts to the open subscheme, where it is regular by `regularC2At_openOver`, and
  `RegularC2At.contDiffAt_chart` applies.

## Existence

`exists_pointChart`: if `X ⟶ Spec ℂ` is smooth, every complex point `x` of `X` lies in the
source of a point chart `c : PointChart X d` for some `d`. Take an affine open `V ∋ x` on
which `X` is smooth of some relative dimension `d` over `ℂ`, and the chart at the lift of `x`
of the Library's regular atlas `Analytic.smoothAffineRegularAtlas` of the affine smooth scheme
`openOver ℂ X V`.
