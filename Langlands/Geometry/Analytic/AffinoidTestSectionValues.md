# Point values of compatible affinoid test sections

## Setting

`K` is a complete ultrametric field in universe `u`, and `A` is an
object of `K.CompatibleCategory.{u, v}`, a compatible affinoid atlas
presentation over `K`. No Hausdorff or compactness assumption is made
on the space of `A`. Write `Q` for the localization functor on
compatible presentations and `S` for the saturation
`saturationFunctor.obj A`, whose atlas has a chart for every affinoid
domain of a chart of `A`. The ambient object is
`X = withField K (Q.obj A)` in `SpaceOverField`, the category of
analytic spaces over varying fields; its underlying space is the space
of `A`, which is also the space of `S`.

`AffinoidTestSections X`, defined in `AffinoidTestSections`, is the
ring of families `s` that assign to every `AffinoidTest P` of `X` (a
greatest-chart presentation over some complete ultrametric field with
an arrow `P.map` to `X`) an element `eval P s` of the algebra of the
greatest chart of `P`, compatibly with the bounded pullbacks along all
arrows of tests over `X`. Throughout, `s` is an element of this ring.

A point of the Banach spectrum of an algebra is a bounded
multiplicative seminorm; for such a point `y` and an element `b`,
`y b` is a real number, the absolute value of `b` at `y`. For an index
`i` of the atlas of `S`, the chart `i` is a map from the Banach
spectrum of the algebra of `i` to the space of `A`.

## Declarations

`saturatedChartTest A i`, for an index `i` of the atlas of `S`, is the
`AffinoidTest` of `X` with ground field `K`, greatest-chart
presentation that of `saturatedChartProbe A i` of
`SemilinearAffinoidProbeNormalization`, and map the arrow of that
probe. The algebra of its greatest chart is the algebra of the chart
`i` of `S`.

`absoluteValue A s x`, for a point `x` of the space of `A`, is a real
number. It is defined by choosing an index `i` of the atlas of `S` and
a point `y` of the spectrum of the algebra of `i` with chart value
`x`, which exist because the chart ranges of an atlas cover the space,
and taking `y (eval (saturatedChartTest A i) s)`.

`absoluteValue_chart` proves that the choice does not matter: for
every index `i` and every point `x` of the spectrum of the algebra of
`i`, `absoluteValue A s` at the chart value of `x` equals
`x (eval (saturatedChartTest A i) s)`. The proof compares two charts
`i` and `j` through the same point. By the net property of the atlas
(`IndexedAffinoidAtlas.exists_chart_inter`) there is a chart `k` whose
range contains the point and lies in both ranges. For a chart
contained in another, `saturatedChartSubprobeMap` of
`SemilinearSaturatedProbeCover` is an arrow of tests over `X`; the
compatibility of `s` identifies the value on the smaller chart with
the bounded pullback of the value on the larger one, and
`fieldChangingPullback_chart` of `FieldChangingTopChartPullbacks`
identifies the image of the spectrum point under that pullback with
the given point of the larger chart, the charts being injective.

`continuous_absoluteValue` proves that `absoluteValue A s` is a
continuous real-valued function on the space of `A`. The chart ranges
of `S` form a quasinet, so by `IsQuasinet.continuous` it suffices to
prove continuity on each chart range; a chart is an embedding, and on
the spectrum the function is the evaluation of a fixed element of the
algebra, which is continuous.

`absoluteValue_le_of_chartCover` takes an index type `I` in an
arbitrary universe, a family `i : I → S.presentation.atlas.Index` such
that every point of the space of `A` lies in the range of some chart
`i k`, a real number `ε` with no sign condition, and the bounds
`x (eval (saturatedChartTest A (i k)) s) ≤ ε` for all `k` and all
points `x` of the spectrum of the algebra of `i k`. It proves
`absoluteValue A s x ≤ ε` for every point `x`.

`absoluteValue_ofTopAlgebra` takes a `TopChartPresentation` `P` over
`K` with universes `max u v`, an element `b` of the algebra
`P.topAlgebra` of its greatest chart and a point `x` of the spectrum
of that algebra. For the section `ofTopAlgebra P b` of
`AffinoidTestSections`, the family of bounded pullbacks of `b`, it
proves that `absoluteValue P.compatibleObject (ofTopAlgebra P b)` at
the value of the greatest chart at `x` equals `x b`.

## Scope

The module states no algebraic property of `absoluteValue A s x` as a
function of `s` and does not define a supremum over points. It does
not state the behaviour of `absoluteValue` under `pullback` along an
arrow of `SpaceOverField`, and it does not define the value of `s` in
a residue field at a point. The bound of
`absoluteValue_le_of_chartCover` is tested on charts of the saturation
`S`; the module has no converse statement and no statement for
covers by tests that are not charts of `S`. It does not compare
`AffinoidTestSections X` with sections of a structural sheaf.

## Source

V. G. Berkovich, *Étale cohomology for non-Archimedean analytic
spaces*, Publ. Math. IHÉS 78 (1993), §1.1, defines quasinets and
proves in Lemma 1.1.1(i), printed p. 13 (PDF p. 10), that a subset is
open exactly when its intersection with every member of a quasinet is
open in that member; the continuity criterion used here follows from
it. The definition of a net, printed p. 14 (PDF p. 11), requires the
members contained in an intersection `U ∩ V` of two members to form a
quasinet on `U ∩ V`; this gives the common smaller chart through a
point. In §1.3, printed p. 25 (PDF p. 22), the structural sheaf is
obtained from morphisms to the affine line, with
`Hom(X, A¹) = 𝒜` for an affinoid space `X = ℳ(𝒜)`. V. G. Berkovich,
*Vanishing cycles for formal schemes*, Invent. Math. 115 (1994), §6,
printed p. 557 (PDF p. 19), assumes all analytic spaces Hausdorff and
sets `ρ(f) = max |f(x)|` for an analytic function `f` on an analytic
space; the function `absoluteValue A s` is the pointwise value
`x ↦ |f(x)|` for a compatible test section in place of `f`.

The cited passages do not define sections as compatible families on
affinoid tests, and they do not state the independence of the chart or
the continuity proved here; these are derived from the net property of
the atlas, the comparison maps between nested saturated chart probes
and the spectrum formula for bounded pullbacks in the Library. The
Hausdorff hypothesis of the 1994 paper is not used.
