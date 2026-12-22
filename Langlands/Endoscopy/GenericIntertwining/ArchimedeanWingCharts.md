# Split flags with no zero block

This is a matrix calculation for the full even orthogonal induction of
AGIKMS (arXiv:2410.13504v3, §§1.2–1.3). It derives which component charts
occur in the flag subgroup and in its block diagonal Levi. The form is the
split antidiagonal form over a real or complex field. Labels are integral,
change sign under reversal and never vanish.

`ClassicalForm.wingCoordinates` indexes the axes by two copies of the
negative axes. The second copy uses the reversed partners. For an upper
block triangular isometry the lower left block in these coordinates is
zero. In `wing_det` the Gram identity on a negative axis and the partner
of another negative axis gives $A^t D = 1$ for the two diagonal blocks.
Taking determinants and using the block triangular formula proves that
the full matrix has determinant one.

For the special flag pair, `wing_induction` identifies the upper isometries
with the image under inclusion of the special induction subgroup.
`wing_levi` identifies the block diagonal isometries with the image of the
special Levi. Both use the special flag criteria with the residual-plane
exception excluded by the absence of zero labels. Consequently the full
flag imposes no extra relation exchanging the two component charts.
