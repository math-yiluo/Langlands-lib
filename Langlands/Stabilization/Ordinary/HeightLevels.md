# Transfer of projected tests on the ordinary height domains

Module `Langlands.Stabilization.Ordinary.HeightLevels` works in the namespace
`Langlands.Stabilization.Ordinary.HeightRows.Projected`. It derives a linear
transfer evaluation on the central projections of **all** source components
from `HeightTuple`, `HeightHecke`, `RealizedLevelTarget` and the descent theorem
`ProjectedTransfer.Family.glue` in `TransferGluing`.

## Places, levels and maps

Fix a transfer setup `T` for an ordinary K-group `S.G` over a number field,
transfer data `D`, a central datum `A i` at each source component and a
central datum `B` on the designated auxiliary component. The comparisons `C i`
and `C'` are the `RealizedLevels.Comparison` hypotheses for the respective
groups, central characters, levels and components.

`Pair D A B` consists of a target level, a `TupleLevel` over the same places
on the source, inclusion of `D.exceptional` in those places and agreement with
the target outside subgroup. All infinite places lie in `D.exceptional`.
For every finite `V` containing that set, `pair_at` applies the level existence
statements with `D.good` and goodness off `D.exceptional` on both sides.
`Target.good_iff` converts the target goodness condition. We obtain a pair
over exactly `V`.

For a pair `P`, `source C P` is the simultaneous projection to
`∀ i, (A i).project.range`. The map `target C' P` is `RealizedLevels.Target.realize`
from the original auxiliary tensor space to `P.tgt.space`. The map `geometric`
reads a function from this last space on the designated tuple using `domainEquiv`
and extends it by zero to the full auxiliary height domain. On realized tensors
this composite is `targetRealize` by `Target.realize_domainEquiv` on the
designated tuple and `targetRealize_onTarget` elsewhere (`geometric_target`).

## The stable kernel at one level

`Model P` gives the auxiliary `HeckeModel`, its distribution basis, a regular
normalization and its comparison with the stable orbital integrals in `D`.
The submodule `stablyNull` is the inverse image under `geometric` of the functions
of stably null geometric tests in that basis. For a realized tensor, membership
is equivalent to membership of its geometric Hecke realization in the basis's
stably null subspace. The lemma `mem_stablyNull_iff` rewrites by `geometric_target`
and `HeckeModel.target_apply`, then uses injectivity of the inclusion of the
geometric test space into functions.

`OrbitalData D` assumes `SourceRowStatement`, `TargetRowStatement` and
`StableDetectionStatement` of `HeightRows`. It also records ellipticity,
`ImageCompatible T`, density at fixed height and centralizer at every place,
σ-finiteness of both systems of quotient measures and torus coherence of the
target measures. These are hypotheses for the following deductions.

* `source_zero` combines `TupleLevel.geometric_zero` and `geometric_source`
  with `sourceRow_eq_zero`. This proves vanishing of every relevant source
  row on the kernel of the simultaneous projection.
* `target_null` uses `mem_stablyNull` and the equivalence above. A target
  tensor with all relevant rows zero gives a projected stably null test.
* These give `compatible_quotient` for the projection onto the quotient by
  `stablyNull`. For a linear map `e` on the target norm-one tests, `Stable`
  requires that at each pair the composite of the common section `P.tgt.lift`
  with `e` annihilates `stablyNull` of the given model. This gives
  `compatible_evaluation` for any such `e` and complex module of values.

## Evaluation independent of level

`family` uses all pairs, the relevant rows at each pair, the source projection
and the target realization followed by the common section and `e`.
`enlarges` applies `TupleLevel.project_transition` and `Target.lift_transition`.
Every newly inserted place lies outside `D.exceptional`, so its unit test is
good. Taking the union of place sets and using `pair_at` gives `directed`.
For `covers`, start with a pair at `D.exceptional`, apply `TupleLevel.threshold`
to the desired tuple and choose a pair over the union of the threshold and
`D.exceptional`.

`evaluate` is the resulting glued linear map on the product of the projected
source ranges. It requires `D.Hypotheses`, including local existence and
determination for each finite block and the joint infinite block, and the
fundamental lemma for the units outside `D.exceptional`. For any pair `P`
and any `IsTransferAt D P.tgt.V f g`, `evaluate_match` gives

```
evaluate … (source C P f) = e (P.tgt.lift (target C' P g)).
```

`evaluate_onRange` obtains a transfer at that level by `D.existsAt` and compares
this formula to `Compatible.onRange_match`. Applying the formula twice gives
`independent` for any two matches of the same projected tuple, even at different
levels. The formula determines `evaluate` uniquely by `Family.glue_unique`
(`evaluate_unique`). In particular, changing the geometric models while
retaining the stability hypotheses for the same evaluation leaves the map
unchanged (`evaluate_eq`). No stability theorem for any particular distribution
is assumed as a conclusion of this construction.
