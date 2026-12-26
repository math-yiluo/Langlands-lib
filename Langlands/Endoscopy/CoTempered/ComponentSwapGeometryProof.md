# Compatibility and one-block geometry with component-tempered input

`componentSwapGeometry` proves `ComponentSwapGeometryStatement`. The proof
assembles four Library results. `componentSwapGeometryOf` derives the statement
from `DualSplittingStatement`, `SummandPairStatement`,
`AubertRestrictionStatement` and `LocalIndependenceStatement`, and
`componentSwapGeometry` applies it to their proofs `dualSplitting`,
`summandPair`, `aubertRestriction` and `localIndependence`.

Fix a co-tempered key at the index `H` and let `X` be the Aubert row the
family `U` attaches to it. The tempered relations `L.Relations H X.swap.φ` of
the original parameter come from the top clause of `L.PacketInput G` when
`H = G` and from its lower-degree clause when `H.degree < G.degree`. In
particular they give `R.Compatible` at the swapped key `X.swap.original`.

**Multiplicity freeness.** An assignment of `X` sends the labels of the packet
at the key to the duals under `U.J` of the old tempered labels. The duality is
injective, and `ComponentTemperedSubset` at `X.swap.original`, supplied by
`L.ComponentTemperedInput G`, makes the old labels injective. Hence the packet
is multiplicity-free.

**Compatibility.** Take a presentation `p` with swapped geometry `Z`. Let `Y`
be the residual Aubert row, `q` the presentation of the original key, `e₀` an
assignment of `Y` and `Nt` a realized count at `q`. The second part of
`DualSplittingStatement` applies to the images of `Z` and gives, for each
residual tempered occurrence `d`, a splitting of the induction at `p` with
summands indexed by the summands of `Nt` at the label of `d`. These summands
are then grouped by the residual support labels. `ComponentTemperedSubset` at
`Y.swap.original` makes the residual labels injective, so each fiber of the
total list over a label is the list of summands of a single occurrence, and
the splittings are reindexed along these bijections. For the signs,
`AubertRestriction.overlap_pad` restricts the correction character, `Aligned`
matches the component representatives on the two sides, and the pairing
identity of the realized count `Nt` restricts the original pairing. Together
these give the sign identity on each matched occurrence. This constructs the
counts, the splitting and the sign identity required by `Compatible` at each
presentation.

**One-block comparison.** Let `p` be a presentation with `p.t = 1` and a
realized splitting `S`. The pairing bijection hypothesis at `H` makes the
original pairing injective. The restriction result transports this to the
pairing of the assigned packet. The packet signs square to one, since they are
values of an additive character on vectors with coefficients in `ZMod 2`. The third conclusion of
`SummandPairStatement` then needs `InductionComparisons`. The residual
assignment is a bijection and every class in support occurs, so every
inducing class is `Z.inducing e₀` of some residual occurrence `d`. For such
`d` the comparison uses the presentation `q`, a realized count at `q`, the
normalization and comparison data of `SwapGeometry.Reflection`, and the dual
splitting from `DualSplittingStatement`. With the independence of characters
from `LocalIndependenceStatement` and the given star tests, this supplies
`DiagramStages` for `S`.
