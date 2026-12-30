# Ordered twists on a common co-tempered packet

The two characters determining the ordered embedding in
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin](https://arxiv.org/abs/2410.13504v3),
Remark 1.6.1, p. 22, can involve genuine choices. The argument of
Theorem 5.4.1, pp. 102–103, uses these characters also at the parameter
with the two special linear factors exchanged. This module gives a
conditional application of that calculation to all the choices represented
on one transfer table, with the normalization of §1.6, pp. 21–22.

## Which choices may vary

`Transfers.vary` changes only the system of ordered choices. At a fixed
co-tempered key $x$ let $z$ be the exchanged tempered key. For every
choice at $(x,s)$ other than the distinguished one, `TwistInputs` asks
for a system containing that choice, with `OrderedData` in the installed
geometry. In particular, `WeilChoices` uses the ordered side and the Weil
trace to select the group kind and twisting character. Thus changing one
twist at $x$ can require changing several entries, including entries at
$z$. The cuts, comparison of geometric rows and common twists are those
of [SwapEndoscopy](SwapEndoscopy.md).

The extra character input `Changes` concerns precisely the changed
representatives at $z$ on the **starting** table. It is the point
identity there with the new choice. This input is explicit because the
table version of Hypothesis 5.1.1 fixes one system of choices. If the
system agrees at $z$, the condition is vacuous. If $x=z$, this is an
additional tempered input at the same key. No character identity for
a new non-tempered key occurs in `TwistInputs`.

`TwistCharts` asks for one atlas whose installation is exactly the
extended table of transfers and which covers every ordered choice at
every co-tempered key in the ambient group. This includes the component
condition. Coverage of an external pair of twisted multisets by keys
and the induced embedding are needed to specify a choice via
`Orbital.prescribe`.

## Proof

`construct_all_twists` first applies the joint construction under
Hypothesis 5.1.1 with principal reduction, stage geometry and reference
tests. This supplies the distinguished identities, the assignment and
the split zero-dimensional endpoint. `point_of_changes` combines the
tempered identity from the initial system with the changed entries.
`orderedInput_of_start` and `ordered_for` apply the ordered descent to
the resulting system on the same packets and models.

At each representative `point_of_systems` takes the character identity
from any system containing the desired choice. The equality of the choices
identifies the ordered datum, including its test types and both packets.
In `selected_rows` the equivalence `extendChoice` accounts for all
choices of the extended system. The endpoint comparison `localIndex`
gives the row identity for the table with any one entry selected.
This last step requires no cut calculation on the table with just one
entry changed.

`Atlas.prescribed` now gives `OrbitalCharacters`. This retains the
entire conclusion of [LocalAubertApplication](LocalAubertApplication.md),
the subgroup test conversion and both normalized orbital identities
of [LocalAubertMatching](LocalAubertMatching.md) for each ordered choice.
The product comparison `Charts.product_eq` applies to any two of the
resulting witnesses at the same representative and supported test.

`construct_all_twists_early` obtains Hypothesis 5.1.1 from the lower
degrees and early results. `construct_all_twists1104` instead uses
Hypothesis 1.10.4 with the explicit `Supplement` and the starting endpoint
comparisons, as in [LocalAubertRange](LocalAubertRange.md). Both retain
the geometric, chart and changed tempered inputs. Neither asserts the
existence of the geometric realizations or of matching pure tensors.
