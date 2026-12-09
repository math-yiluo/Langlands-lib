# Siegel representatives for standard block parabolics

The map `positiveDiagonal` embeds the additive real logarithmic coordinates
as a diagonal of positive ideles. Such an idele has the specified positive
scalar at every infinite place and value one at every finite place.

To reduce an adelic matrix modulo a rational block parabolic, first use
standard Iwasawa factorization. Reduce each diagonal block of the triangular
factor by `exists_rational_mul_mem_siegelSetGL` and put its right compact
factor on the right of the ambient triangular matrix. The resulting
triangular factor has diagonal entries equal to a norm-one idele times a
positive real idele. Dividing by the positive diagonal on the right leaves
a triangular matrix in the diagonal norm-one band. The compact Borel band
cover reduces this last matrix by another rational parabolic multiplier.

The Siegel inequalities from each block give the adjacent-coordinate
bounds in `blockSiegelChamber` after taking logarithms. The determinant
norm of a block is preserved by the rational and standard compact block
multipliers. It equals the product of the triangular diagonal norms, so
the sum of the positive diagonal logarithms in a block, multiplied by
the field degree, gives the original sum of Iwasawa logarithms in that
block.
