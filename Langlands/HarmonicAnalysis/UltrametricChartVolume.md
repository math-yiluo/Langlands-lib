# Volumes of lattice images under ultrametric local group charts

This module compares the volumes of two compact open sets in a group `G` when
both are images of lattices under one local chart. The chart relates
coordinate vectors in an ultrametric normed group `W` to points of `G`. The
statements are generic. The module `KottwitzCayleyBoxVolume` applies them to
the Cayley chart of the centralizer of a regular semisimple element over
`ℚ_p`.

## Cosets

For additive subgroups `Y ≤ X` of an abelian group `W`:

- `cosetRep q` is a chosen element of `W` in the coset `q` of `Y` in `X`
  (`Quotient.out`), and `cosetRep_mem` says it lies in `X`.
- `exists_sub_cosetRep_mem`: every `a ∈ X` differs from some representative
  by an element of `Y`.
- `eq_of_cosetRep_sub_mem`: representatives that differ by an element of `Y`
  belong to the same coset.

`measure_addSubgroup_eq_card_mul`: let `ν` be a left invariant measure on
`W`, `Y ≤ X` with finitely many cosets, and `Y` measurable. Then
`ν(X) = [X : Y] · ν(Y)`. `X` is the disjoint union of the translates
`cosetRep q + Y`, and each translate has the measure of `Y`.

## Chart images

`chartImage R X` is the set of points `g` related by `R` to some coordinate
vector in `X`: `{g | ∃ a ∈ X, R a g}`. It is defined for arbitrary types, with
no norm or topology.

`IsUltrametricGroupChart R r` is a structure of four properties of a relation
`R : W → G → Prop` on the closed ball of radius `r` in an ultrametric normed
additive group `W`. Here `G` is a group, and `a, a'` range over the ball.

- `exists_point`: every coordinate vector in the ball has a point.
- `injective`: a point has at most one coordinate vector in the ball.
- `mul`: if `R a g` and `R a' g'`, then `g g'` has a coordinate vector `w`
  with `‖w - (a + a')‖ ≤ ‖a'‖`.
- `inv_mul`: if `R a g` and `R a' g'`, then `g⁻¹ g'` has a coordinate vector
  `w` with `‖w - (a' - a)‖ ≤ ‖a' - a‖`.

The last two say that the group law deviates from addition of coordinates by
at most the size of the varying argument. A Cayley chart has this property
because its deviation is quadratic (see `KottwitzCayleyChart`).

## Volumes

In the following, `X` is an additive subgroup of `W` inside the chart ball,
`Y ≤ X`, and `Y` is the closed ball of radius `ρ` (`a ∈ Y ↔ ‖a‖ ≤ ρ`).

- `IsUltrametricGroupChart.chartImage_vadd`: for `c ∈ X` with point `g_c`,
  the image of the translate `c + Y` is the left translate `g_c · image(Y)`.
  If `g` is the point of `c + y`, then `g_c⁻¹ g` has a coordinate vector `w'`
  with `‖w' - y‖ ≤ ‖y‖`. So `‖w'‖ ≤ ‖y‖ ≤ ρ` by the ultrametric inequality.
  Conversely, the product of `g_c` with the point of `y ∈ Y` has a coordinate
  vector `w` with `‖w - c‖ ≤ ρ`.
- `IsUltrametricGroupChart.measure_chartImage`: if moreover `X/Y` is finite
  and `image(Y)` is measurable, every left invariant measure `μ` on `G`
  satisfies `μ(image X) = [X : Y] · μ(image Y)`. The image of `X` is the union
  of the translates `g_q · image(Y)` over representatives `q`. These are
  pairwise disjoint because the chart is injective on the ball.

So two lattices in the chart ball that contain a common small ball `Y` with
the same index have images of the same volume. This is the additive count
`measure_addSubgroup_eq_card_mul` transported through the chart.
