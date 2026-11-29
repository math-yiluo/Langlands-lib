# The maps of the original Harris CM charts into the orbit realization

The base `S` and the charts `g i : W i ⟶ S` are connected locally Noetherian
admissible CM schemes. The charts carry compact Tate-normalized
representatives of classes at a Harris level `U`, each with its anchor
geometric point `M.point i` and its original monodromy-fixed level there.
The further input is a polarized descent model `R` of a group Čech datum on
the assembled abelian scheme, a rational algebra action `ρ` on the global
abelian scheme of `R` whose pullback along every chart map is the
transported chart action `PolarizedCoverDescent.actionAtChart`, and
connected geometric-point Hom faithfulness. These give the global positive
polarized action `positiveAction` on `S`, formed with a reference chart
index. The last input is a supplied `DiscreteActionRealization` `Q` of the
monodromy action on the raw Harris Weil orbits of this global action at a
reference geometric point `s` of `S`.

`PolarizedCoverDescent.chartFixedRawOrbit` transports the original level of
the `i`-th chart at its anchor by the inverse chart comparison and views it,
through the base-change comparison `chartRawOrbitEquiv`, in the raw orbit
set of the global action at the image of the anchor in `S`. The base-change
comparison intertwines the fundamental group of the chart with its image in
the fundamental group of `S`. The chart level is fixed by its own group, so
its image is fixed by that image subgroup.

`PolarizedCoverDescent.chartOrbitMap` is the resulting morphism over `S`
from the connected chart `W i` into the realizing scheme `Q.over`, given by
`harrisWeilRawOrbitTestHom` with a chosen path from `s` to the image of the
anchor. Such a path exists because `S` is connected and locally Noetherian.

`PolarizedCoverDescent.chartOrbitMap_eval` evaluates this map at another
geometric point `a` of the chart, given an isomorphism `p` of finite étale
fibre functors of `W i` from the anchor to `a`. The representative moved
along `p` has its original level at `a`. By
`PolarizedCoverDescent.chartLevelIso_raw_path`, the isogeny comparison
commutes with transport along `p`, and the base-change comparison commutes
with it as well. The value of the map at the image of `a` is therefore the
raw orbit obtained by applying the chart comparison and base change to the
original level of the moved representative at `a`.
