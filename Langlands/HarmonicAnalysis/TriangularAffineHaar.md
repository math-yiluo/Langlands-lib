# Inversion and Haar scaling of a triangular affine map

The proof applies the inverse diagonal blocks to remove the diagonal
scaling. This leaves a triangular translation \(x\mapsto x+b(x)\).
To find a preimage of \(y\), iterate \(x\mapsto y-b(x)\) from zero.
An induction shows that after \(m\) iterations the coordinates of
height less than \(m\) are independent of the starting point. After
one more iteration than the maximum height the result is a fixed
point, and the same independence gives uniqueness. The inverse is
continuous as a finite iteration of continuous coordinate maps.

`finiteTriangularTranslation` gives measure preservation for the
translation. The pushforward through the diagonal blocks is the
product of their pushforwards, and `pi_nnreal_smul` gives the product
of their scaling factors.
