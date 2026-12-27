# Ordinary transfer on the realized geometric Hecke spaces

`Langlands.Stabilization.Ordinary.HeightHecke` specializes the comparison in
`HeightTransfer` to the Hecke spaces of `GeometricTests.hecke`. The declarations
are in `Langlands.Stabilization.Ordinary.HeightRows`. This construction is derived
from the realization maps of `Ordinary.RealizedTests` and `Ordinary.RealizedTarget`
and the orbital formulas of `Ordinary.HeightRows`.

## Test functions and restrictions

`geometric_source` identifies `RealizedTests.LocalLabels.geometric` for the source
labels with `sourceRealize`. By tensor extensionality it suffices to compare the
products at a point of the height domain for a pure tensor. On each finite block
and on the single joint infinite block the evaluations agree by definition.
The target equality is built into `targetRealize`, which uses
`RealizedTests.TargetLevels.geometric` including extension by zero off the tuple
of localizations of the designated auxiliary component.

For a global K-group with specified central torus, character and transfer levels,
`HeckeModel` records the inclusion of the local central points in the height
domain, the archimedean compact data, their compatibility with the levels, and
the smoothness and compact support statements of `RealizedTests`. The finite set
of places contains all infinite places. `HeckeModel.tests` is the corresponding
space of geometric Hecke tests.

Within `HeckeModel`, `source` and `target` are the two `toHecke` maps, with the
target passing through `TargetLevels.toLevels`. The lemmas `source_apply` and
`target_apply` identify their values with the two realizations used by the
orbital formulas. Under the respective `LiftStatement` hypotheses,
`source_surjective` gives surjectivity on the source and `mem_range_target`
characterizes the target range by `OnTarget`. The latter follows from the
support criterion `TargetLevels.mem_range_toHecke_iff`. For a singleton auxiliary
component set `target_surjective` gives surjectivity as well.

## Stable evaluation and matching

`compatible_evaluation` applies `compatible_of_le` to the two equalities of
functions. It gives `ProjectedTransfer.Compatible` on `relevant` for the source
map and the target map followed by any linear evaluation annihilating the
stably null subspace of the given target distribution basis. Its assumptions
include the two row statements and stable detection, ellipticity, the character
comparison, local density, the measure conditions and `StableNormalization`.

`HeckeModel.transfer` supplies these same maps to `heightTransfer` for a
realized representative of a proper class, with quasi-split designated auxiliary
component and all exceptional places in the specified set. Its `compatible`
field uses the stable quotient. Thus `onRange_eq_of_match` computes the value on
each realized matching pair. Under the local transfer hypotheses the source
lifting statement supplies the surjectivity in `exists_match`. The admissible
version in `HeightTransfer` additionally requires `RealizedTransfer.AdmissibleLift`.
The lifting, smoothness, compact support and orbital comparison statements remain
hypotheses of the results that use them.
