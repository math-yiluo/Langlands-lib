# Positive Lie directions of the actual Harris line stabilizer

`HarrisRealPositiveDirection` describes a real Lie vector in a positive
adjoint eigenspace of the split generator. `HarrisPositiveExponentialStatement`
asserts that the exponential of each such vector, at every real time, has
multiplier one and trivial relative rank-one twist. The point
`harrisRealPositivePoint` records membership in the actual isotropic-line
stabilizer.

The calculation concerns the positive root directions for the parabolic used
in rank-one induction. It uses the actual split generator from
`HarrisRealSplitParameter`. The Lie multiplier vanishes on a bracket, so it
vanishes on a positive eigenvector. The distinguished matrix of the vector is
in the positive Witt matrix algebra by comparing the split bracket entry by
entry. Its first Witt column is zero, since that column has the maximal split
weight. In the signature basis this says that the vector kills the chosen
isotropic column.

To pass to the exponential, the rank-one matrix with this isotropic column
semiconjugates the zero matrix to the distinguished block. Exponentiating the
semiconjugacy shows that the group exponential fixes the column. Its line
character and multiplier are both one, so the relative logarithmic weight is
zero and the relative twist is one.
