# The descended fixed Harris CM level orbit

The base `S` and the charts `g i : W i ⟶ S` are objects and morphisms of the
category of connected locally Noetherian admissible Harris CM bases. The
chart maps are étale and their images cover `S`. The charts carry classes at
a Harris level `U` that form a matching family in the connected unpointed
Harris CM presheaf, with compact Tate-normalized representatives. Connected
geometric-point Hom faithfulness and geometric coarse rigidity at `U` are
hypotheses. They enter the Čech datum `coverDatum` of the matching family.
The supplied geometric input is a polarized descent model `R` of that datum
and a rational algebra action `ρ` on its global abelian scheme whose
restriction along every chart map equals the transported chart action
`PolarizedCoverDescent.actionAtChart`. With a reference chart index these
give the global positive polarized action `PolarizedCoverDescent.polarizedAction`
on `S`.

`PolarizedCoverDescent.gluedLevel` is an element of the monodromy-fixed
Weil-compatible level set of that global action at a chosen geometric point
`s` of `S` and at the level `U`. Its construction takes the realization
`harrisWeilRawOrbitRealization` of the raw-orbit monodromy action at `s`.
The chart maps `PolarizedCoverDescent.chartOrbitMap` into the realizing
scheme agree on geometric overlaps, by
`PolarizedCoverDescent.chartOrbitMaps_match`. They therefore glue over the
jointly surjective étale family by `glueTestMaps`. Evaluating the resulting
section at `s` with `baseFixedElement` gives the fixed orbit.

`PolarizedCoverDescent.gluedLevel_atChart` computes this orbit on each chart.
Take a geometric point `a` of the chart `W i`, a path `p` in `S` from `s` to
the image of `a`, and a path `q` in the chart from its anchor point to `a`.
The restriction of the glued section to the chart is the chart map, and
evaluation of a section is independent of the path. Transporting the glued
orbit along `p` therefore gives the raw orbit of the chart's local level at
`a`, moved along `q`, after the inverse polarized chart comparison and
pointed base change. The formula holds for all such paths `p` and `q`.
