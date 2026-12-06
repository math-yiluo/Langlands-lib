# The middle block of the Harris isotropic-line stabilizer

In the distinguished signature \((r+1,1)\), the first Witt vector spans the
standard isotropic line. Pairing this vector with a vector in Witt coordinates
is twice the latter vector's last coordinate. A similitude stabilizing the
first line therefore stabilizes its perpendicular hyperplane.
`harrisWittParabolicMatrix_preserves_flag` expresses the resulting zeros in the
first column and last row.

The middle block acts on the perpendicular hyperplane modulo the isotropic
line. In a product of two stabilizer matrices, the contributions to the middle
block from the first and last coordinates vanish by the two flag identities.
This proves multiplicativity of the middle block. Applying it to a matrix and
its inverse gives `harrisParabolicMiddleBlock` with values in matrix units.
Restricting the continuous Witt matrix map to the middle coordinates proves
continuity of the underlying matrix. Composing with inversion in the
stabilizer gives continuity of the inverse matrix. When \(r=0\), the middle
block has no coordinates.
