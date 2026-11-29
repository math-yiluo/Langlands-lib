# Lowering the simple-character level

`simpleCharacterLowering` proves `SimpleCharacterLoweringStatement`, the
level-lowering theorem of Bushnell and Kutzko, *The admissible dual of
GL(N) via compact open subgroups* (1993), (3.5.9), printed pp. 121–122
(PDF pp. 133–134). The literature ID is
`bushnell-kutzko-1993-admissible-dual-gln`, with SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.

The theorem applies `simpleCharacterLoweringReduction` with the group
properties, restriction, choice independence and twisting, intertwining,
commutator pairing, coherence, covariance and simple approximation.
The reduction uses the commutator pairing and the core approximations to
identify \(H^m\) for the two strata. It lifts a common character of
\(H^{m+1}\) to a depth-\(m-1\) character for each stratum. The ratio of
the lifts gives a parameter perturbation, and the refinement step constructs
a first stratum equivalent at depth \(m\) that shares a depth-\(m-1\) character
with the second. Coherence gives equality of the character-pair sets at that
depth. [Lowering reduction](SimpleCharacterLoweringReduction.md)

`simpleCharacterRestrictionTheorem` supplies restriction and
`simpleCharacterPairing` supplies the pairing.
For coherence, `simpleCharacterCoherenceFromRatios` uses the lattice and group
properties, restriction, self-intertwining, relative determinant factorization
and ratio intertwining. The determinant factorization follows from
`intertwinedUnitCharacter` on the positive-depth unit group over the generated
field. `simpleCharacterRatioIntertwining_of_covariance` supplies ratio
intertwining by cancelling the common multiplier in the covariance formulas
for the two characters.
