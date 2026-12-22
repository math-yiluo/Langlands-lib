# Classical orbit charts for the rational Aubert operators

The principal transfer uses the identity subgroup of the classical packet
group. This internal construction turns the rational coordinates used for
Aubert duality into the ordinary orbit charts of `AubertCoordinates`.

For a connected packet entry the distinguished subgroup contains every
element. `PrincipalCuts.whole` sends each element to itself with its proof of
membership. Its pushforward of Haar measure is the measure induced on the
subgroup. To see this, push both measures along the inclusion. One gets the
original measure on one side and its restriction to the whole group on the
other. The inclusion is a measurable embedding, so this proves `whole_haar`.

`LocalGroup.RationalChart.connectedChart` first pushes the point measure
along the rational identification and then uses `whole_haar`.
`PacketTable.Operators.orbitChart` takes that identification and the
connectedness proof directly from the packet table. It requires the rational
measure to be the point measure used by this operator.

`LocalGroup.RationalChart.identityChart` also works for a full even
orthogonal group. It takes a rational identification with the identity
subgroup itself and the pullback of that subgroup's Haar measure. Mapping
back cancels the inverse equivalence. This construction assumes the
identification, and does not identify measures on different components.
