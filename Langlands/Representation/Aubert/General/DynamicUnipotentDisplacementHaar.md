# Twisted conjugation on the actual unipotent radical

`unipotentDisplacementDeterminant` is the determinant of \(1-\operatorname{Ad}(m)\)
on the Lie kernel of the represented identity-limit subgroup. The proof uses
the actual adjoint action of the cocharacter centralizer. In the rational graded
coordinates of the radical, its differential has the block triangular matrix
of the published graded-coordinate construction. Subtracting that matrix from
the identity and taking weight blocks gives the induced linear displacements
on the actual vector quotients. The determinant of the Lie displacement is the
product of the determinants of these blocks.

`exists_displacementVectorFiltration_of_smooth` constructs this filtration
for a smooth affine group over a nonarchimedean local field, given the
represented centralizer and radical with affine radical and a nonzero Lie
displacement determinant. The homogeneous generators have positive weights.
The subgroup at step \(r\) is given by vanishing in weights at most \(r\),
and the coordinates of weight \(r+1\) give an additive quotient map with
kernel the next step. Setting all other coordinates to zero gives a
continuous section, so each quotient map is surjective and open. The
filtration ends at the largest weight, with length zero for an empty set
of generators. The nonzero product of block determinants makes every
quotient displacement invertible.

For a connected reductive group, `map_dynamicUnipotentDisplacement` uses
the finite filtration result to compute the pushforward of an arbitrary Haar
measure on the radical by \(u\mapsto(mum^{-1})^{-1}u\). Its scale is the inverse
of the absolute value of the Lie displacement determinant. The radical compact
open cover is the published dynamic unipotent cover. This is an internal measure
calculation for the compact normalization in Waldspurger's Lemma V.3.1.
