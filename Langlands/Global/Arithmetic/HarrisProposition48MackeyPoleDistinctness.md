# Distinct supercuspidal Mackey components from the pole comparison

For an auxiliary exact-stabilizer problem in Harris's Proposition 4.8, the
supercuspidal components of Mackey constituents from distinct double cosets
at a place above the auxiliary place are nonisomorphic.

The proof gives each constituent the induced relative Weil representation of
its Mackey character, using `weakInductionAssociation`. The Mackey characters
inherit relative regularity and conjugate inversion. These properties give
irreducibility and unitarity of the induced Weil representations.
An isomorphism of the two supplied supercuspidal components would identify
the corresponding continuous exact Weil classes by
`localExactClass_eq_of_associatedSupercuspidalIso`. The comparison uses the same
top place and characterized local Weil map for both constituents.

Restriction to the top completion expresses each exact class as a sum of
the character lines of its conjugate norm family. Equality of those sums
matches the two families' local components with multiplicities. This contradicts
`Proposition48Problem.not_sameFiniteComponentsAt`, the consequence of the
exact-stabilizer condition for distinct double cosets. The argument combines
the auxiliary distinctness required by Harris (1998), Proposition 4.8, with
Henniart's pole comparison for weakly associated pairs.
