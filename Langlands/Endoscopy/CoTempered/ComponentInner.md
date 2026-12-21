# Recovering the assigned summand from both virtual characters

`ComponentEuler.summand_of_terms` identifies a full terminal realization
with the assigned dual up to the split center correction. It supplies
`ComponentAssignment.Summand`, and hence the equivalence in
`Summand.assigned` using `CenterRanks.trivial_on`. It works for either
restriction type. In particular, neither irreducibility of the terminal
realization nor a connected intertwiner to the dual is an input.

This argument combines the two rank conventions of AGIKMS
(arXiv:2410.13504v3), §4.2 with the signed terminal realization from
Appendix B. It is an internal deduction for the given
`LocalGroup.AubertModels`.

## What is required of the virtual distributions

Let \(m\) be the terminal degree, \(z\) the split center rank and \(f\)
its fixed rank. The input assigns support rank \(m+z\) to the label and
satisfies `Computes` there. `InnerTerms` specifies the inner distribution
on tests supported on the identity subgroup. It sums all terms on the
restricted test with weight \((-1)^{z+|s|}\) for removed set \(s\).
`StableTerms` specifies the outer distribution using stable sets with
weight \((-1)^{f+\#\text{orbits in }s}\) on the translated restriction.
The subgroup Haar measure is induced by the full one.

The terminal complex on the chosen packet representative must satisfy
`ExactTerminal`. Given a full equivariant realization, `inner_of_terms`
transports `terminalExtension_inner` and multiplies by the center sign
\((-1)^z\). Thus the inner trace has precisely the assigned sign.
`outer_of_stable` supplies admissibility and the outer trace with the
additional factor \((-1)^{z-f}\).

## Why this determines the representation

`ComponentAssignment.summand_of_characters` treats any specified quotient
character. Its twist leaves the assigned character unchanged on inner tests
and multiplies it by the value at the outside representative on outer
tests. The two formulas and `Computes` give equality with the twisted
assigned character on these two spaces. Every test is the sum of its inner
restriction extended by zero and a test vanishing on the identity
subgroup, so the distributions agree everywhere.

By `CharacterSeparation.MatchesCorners.irreducible` the terminal
realization is irreducible, since the twisted assigned representation is.
Character separation gives a full equivalence. Its restriction gives the
nonzero connected map because the quotient twist disappears there. In
`summand_of_terms` the character is the quotient character to the power
\(z-f\), the same correction as for the normalized scalar in `ComponentRanks`.
