# The sign and the virtual character from one duality

`PacketTable.GeometricOperators.SignInput` links the Jordan reduction for
AGIKMS §5.4 and Appendix B to the operators on a single packet table. It
requires the duality of those operators, common Weil labels and the trace
catalog, the induction and derivative branches with their rank comparisons,
and a cuspidal condition on reduced discrete entries. It does not construct
the branching identities or deduce cuspidality from the Jordan parameter.

For a positive-degree full orthogonal group the terminal condition uses
`ExtensionSystem.RationalSupport` for the inclusion of the constituent
on the identity subgroup. `RationalSupport.Cuspidal` tests the pullback
of that constituent itself. The cuspidal series index must be the whole
root set, so `rank_cuspidal` reduces the support rank to the rational
character rank of the connected group. The connected case uses the
corresponding result on the original representation. In both cases the
terminal hypothesis requires this rational character rank to vanish.
At the trivial orthogonal endpoint the rank is already zero.

`SignInput.derivatives` combines these rank calculations, linear
independence of the distribution characters, the formula for the sign
of the chosen model, and the Weil label comparisons. Applying the
Jordan reduction and `localAubertSign` gives the distinguished-element
equation. `SignInput.star_virtual` pairs this equation with the virtual
character computation for the very same duality in the whole degree range.
