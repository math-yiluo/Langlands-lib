# Paired words on the two covers

`CoverComparison.paired_link` proves that the projections of a comparison pair
are paired words, even after the second element is multiplied on the right by
a principal torus point. It gives the same conclusion for the two inverses.
`Chart.PairedWords` unfolds to the pairing condition in `Chart.PairedNormalizers`.

The proof pulls this relation back along the two projections. Multiplication
preserves it by `Chart.PairedWords.mul`. For two coroot values, the character
formulas in `Chart.CoverGenerators.projects` reduce the condition to matching
integer powers of the two tame scalars. This follows from `SameGradedTerm.zpow`.
Induction on coroot columns therefore pairs the two torus evaluations related
by leading transfer. The same induction pairs the identity with a principal
torus point, since a principal unit has the graded term of one.

Each lift is paired by the one-letter word with scalar one. The squares of the
two lifts belong together to the torus graph by `graph_square`. Consequently
the inverse lifts are paired too, by writing each as the inverse of its square
times the lift. Induction in the comparison subgroup now tracks the pairing
simultaneously in both directions, reversing the order of factors for the
inverses. In particular the inverse principal correction goes on the left.
