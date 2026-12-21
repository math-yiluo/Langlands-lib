# The connected parabolic terms in the two Aubert comparisons

The principal comparison in `LocalPrincipalData` uses the signed sum of
induced Jacquet characters on the distinguished open subgroup. The ordered
comparison uses `PacketTable.Models.Induction` from `LeviExpansion` on a
component of the full group. This module identifies the first normalization
with the calculation at representative zero in the second comparison, given
compatible lists of parabolics. The identification is a consequence of the
definitions of the two character sums.

For `LocalGroup.Cuts` on an acting subgroup \(H\) and an identification
\(H=L^\circ\), `SameParabolic` compares a cut with an ordinary parabolic.
It requires equality of the parabolic, Levi and unipotent subgroups after
transport to \(L^\circ\). In `inducedTrace_eq_term`, substituting these
equalities gives the same normalized Jacquet and induction functors on
the restriction of the entire representation. Both traces evaluate the
restricted test against the pullback of the full Haar measure along
the subgroup inclusion. In particular the comparison does not select
an irreducible constituent of the restriction or rescale the Haar measure
in the even orthogonal case. The independent Levi Haar measures do not
enter this induced trace.

`alternating_eq_terms` reindexes the sum using a bijection with the standard
labels of `LocalPrincipalSigns`. The rank equality in its hypotheses
preserves each coefficient \((-1)^{\dim A_P}\), including the extra split
central direction counted by `splitRank`.

The zero representative lies in the plus subgroup. Thus `acting_zero`
identifies its acting group with the distinguished subgroup, and each
connected test satisfies the required support condition. Applying
`Models.Induction` to that test and reindexing proves
`GLComparison.PrincipalData.normalized_of_induction` for the duality
defined by the same models. The bijection, subgroup and rank equalities,
and component calculation are hypotheses. No matching or compatibility
with endoscopic transfer is used in this identification.
