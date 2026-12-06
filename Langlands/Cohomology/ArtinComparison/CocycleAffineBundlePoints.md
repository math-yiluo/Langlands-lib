# Pointwise sections of an affine cocycle bundle

Let `R` be a scheme over `Spec ℂ`, `U : ι → R.left.Opens` a Zariski cover
(`⨆ a, U a = ⊤`), and `g a b` a matrix of regular functions on
`U a ⊓ U b` satisfying the regular matrix cocycle conditions
(`IsRegularMatrixCocycle`). The module `CocycleAffineBundle` glues the relative
affine spaces `𝔸(κ i.tag; i.opens)` over the tagged subopens `i : Chart U` of the
cover into `totalSpace`, with the affine projection `projection` and the open
immersions `chart i`; each chart is the full inverse image of its base open
(`isPullback_chart`).

Let `v a` be a vector of holomorphic functions on the complex points of `U a`
satisfying the holomorphic cocycle law `IsHolomorphicCocycleSection R U g v`:
on the complex points of `U a ⊓ U b`, `v a` is the analytification of `g a b`
times `v b`. This is the holomorphic counterpart of a section of the vector bundle
defined by the cocycle, written in its trivializations. This module turns such a
family into complex points of `totalSpace`, and recovers regular coordinates from
an algebraic section through those points.

## Definitions

- `totalOver` and `projectionOver` regard `totalSpace` and `projection` as an
  object and a morphism over `Spec ℂ`.
- `pointInOpen p W hp` factors a complex point `p` of `R` through the open
  immersion of `W` when the closed point of `Spec ℂ` maps into `W`, and
  `zariskiPoint p W hp` is the same point viewed in `complexZariskiOpen R W`.
- `coordinateValue v p i hp k` is the value of `v i.tag k` at `p`, and
  `pointInChart v p i hp` is the complex point of the chart `𝔸(κ i.tag; i.opens)`
  lying over `pointInOpen p i.opens hp` with these coordinates
  (`AffineSpace.homOfVector`).
- `pointSection hU g hg v p` is `pointInChart v p i _` followed by `chart i` for
  the chart `i` of a cover member containing `p`, chosen by `Classical.choose`.

## Results and proofs

`evaluate_restrictTop` evaluates the restriction `restrictTop h a` of a regular
function `a` on `W'` to the top sections of a smaller open `W` at a point
factored through `W`: the value is `complexLocalValue R W' a` at that point.
The proof identifies `restrictTop h` with `W.ι.appLE` (`restrictTop_eq_appLE`),
composes section maps with `Scheme.Hom.appLE_comp_appLE` and
`pointInOpen_ι`, and compares with the evaluation homomorphism
`complexSectionEvaluate` of the module `ComplexSectionPoints`, using
`complexSectionEvaluate_apply`.

`pointInChart_transition` shows that the chart point over a smaller chart `i`
maps under `transition g hij` to the chart point over a larger chart `j`. Both
lie over the same base point. Their coordinates agree after the injective map
`Scheme.ΓSpecIso` to `ℂ`: evaluating at the chart point is a ring homomorphism,
so `RingHom.map_mulVec` evaluates the linear coordinate change of
`linearTransition_coord` entrywise, the matrix entries evaluate to local values by
`evaluate_restrictTop`, and the holomorphic cocycle law evaluated at `p` gives the
coordinates of `v j.tag` at `p`.

`pointSection_left` computes `pointSection` in every chart containing the base
point: both charts receive the chart point of their overlap
`Chart.overlap` through transitions, and transitions commute with the chart
immersions (`transition_chart`). `pointSection_projection` follows from
`chart_projection`, so `pointSection` is a section of `projectionOver` on
complex points.

`exists_regular_of_section` takes a morphism `σ : R.left ⟶ totalSpace` with
`σ ≫ projection = 𝟙`, whose composite with each complex point `p` is
`pointSection p`, and produces regular functions `w a k` on `U a` with
`complexAnalytification R (U a) (w a k) = v a k`. Since `chart` of the member
`U a` is the full inverse image of `U a` (`isPullback_chart`), the restriction of
`σ` to `U a` lifts to the affine chart; `w a k` is the pullback of the `k`-th
coordinate function by this lift. At each complex point `p` of `U a`, the lift
composed with `pointInOpen` is `pointInChart`, by `pointSection_left` and
cancellation of the open immersion `chart`; hence `w a k` evaluates at `p` to the
coordinate `v a k` at `p`, by `evaluate_restrictTop` and `pointInChart_coord`.

## Provenance

The construction is the standard description of the vector bundle attached to a
transition cocycle through its local trivializations, carried out on complex
points of the glued scheme. It supports the algebraic graph method for sections
in Serre, *Géométrie algébrique et géométrie analytique* (1956), §19,
Propositions 14–15, used for the proper GAGA comparison of global sections
(SGA 1, Exposé XII, Corollaire 4.3).
