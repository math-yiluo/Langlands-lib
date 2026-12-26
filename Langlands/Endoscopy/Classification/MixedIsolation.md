# Isolated rows at the first mixed degrees

The distinction between the two special linear actions, the block expansion
and the order of local comparisons come from Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§§1.5–1.6 and 1.10. This module applies `DegreeFiveMixed` to the local
induction of `GeneralStep` and the late range in `LateStages`.

## Which parabolics can occur?

`PacketTable.DistinctGood.noProper` works in every degree. Suppose all blocks
are good and the good family is injective. The first general linear block of
any proper induction occurs in the expansion, hence is good. Its two
inserted places are distinct by the bijection of places but have the same
block, a contradiction. The argument also applies to inductions allowing
general linear blocks without a self-duality condition. For a presented
non-tempered key satisfying `PairRemoval`, the converse follows from
`PairRemoval.proper`, which constructs an induction with a single general
linear factor when `DistinctGood` fails.

A self-dual `Presentation` must therefore have zero general linear factors.
Its residual key equals the original one. The residual places must be fixed
by injectivity of the block map, and there are no inserted places. Thus
`DistinctGood.eq_whole` proves equality to the specified identity presentation,
including its bijection of places.

## The mixed input

`PacketTable.PairedModels` asks for conjugate-dual compatibility just on the
chosen half of the paired remainder. `TensorCatalog.pairedModels` supplies
it from the uniform catalogue condition. In standard degree at most five,
`LocalSystem.mixed_globalCase` puts every mixed key with this compatibility
in the range of the late global comparison. The degree is positive by
non-temperedness and `mixed_distinctGood` supplies the block condition.
This applies in particular to the sum of the two planes for split SO₅.

`LocalSystem.mixedRow_iff_isolated` removes the proper branch at such a key.
`LocalSystem.IsolatedInput` allows the isolation to use the same smaller
packets, restricted comparison and tempered and co-tempered relations as
`MixedInput`. Applying the equivalence at each mixed key proves
`mixedInput_iff_isolated`. The equivalence leaves the isolated coefficients,
the identification with the table, and the character and operator tests as
inputs. Membership in `GlobalCase` still requires the subsequent global
comparison to obtain unitarity.
