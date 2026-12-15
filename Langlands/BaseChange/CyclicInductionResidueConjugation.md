# Integral conjugation for elements with irreducible reduction

`cyclicInductionResidueConjugation` proves `CyclicInductionResidueConjugation`.
For an integral invertible matrix in positive dimension over a nonarchimedean local field,
assume its residue characteristic polynomial is irreducible. Its conjugacy class meets the
integral subgroup in a single orbit under that subgroup. This is the conjugation property
needed to evaluate the spherical unit by a single conjugation box.

The argument combines `ResidueRigidity.exists_integral_scaling` with
`isUnit_cyclicBasisMatrix_of_irreducible`. Write the conjugator as a scalar times an integral
matrix with nonzero reduction $X$. The conjugation identity gives $AX=XB$ over the residue
field, where $A$ is the original reduction. Choose $v$ with $Xv\ne 0$. The cyclic basis
matrix of $A$ at $Xv$ factors as $X$ times the cyclic matrix of $B$ at $v$. Taking determinants
shows that $X$ is invertible. The integral matrix therefore has unit determinant and effects
the desired conjugation.
