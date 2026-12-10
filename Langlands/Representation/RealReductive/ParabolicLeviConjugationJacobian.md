# Transverse conjugation determinant for the Levi slice

`leviSliceRange` and `leviSliceRangeEquiv` realize \(L_0=MA\cap{}^0G\) inside the image of \({}^0G\) in the ambient units. Its Lie algebra `leviSliceRangeLie` is the intersection of the Levi Lie algebra with \({}^0\mathfrak g\), expressed as a submodule of \({}^0\mathfrak g\). The closed-subgroup theorem gives `isExpLieSubgroup_leviSliceRange` by testing membership of each one-parameter subgroup in both factors of the intersection.

For \(z\in L_0\), let \(J(z)\) be `nilradicalLangJacobian z` and \(H(z)\) be `splitCoord z`. Under the inner type hypothesis, `abs_weylDenominator_leviSliceRange` proves
\[
 \left|\det\!\left(1-\operatorname{Ad}(z^{-1})
               \mathrel{\big|}_{{}^0\mathfrak g/\operatorname{Lie}(L_0)}\right)\right|
   =\bigl(J(z)e^{\rho(H(z))}\bigr)^2 .
\]
Projection onto the two nilradical factors of `leviNilradicalDecomposition` has kernel the Levi Lie algebra. Its restriction to the zero Lie algebra is still surjective because the split centre lies in that kernel and complements the zero Lie algebra. On the quotient, the adjoint difference acts by the two nilradical blocks from `ParabolicDiscriminant`. The determinant of the opposite block has the same absolute value as the nilradical Lang Jacobian at \(z^{-1}\). The inverse identity for this Jacobian then gives the displayed square.

For a group of connected real points, `weylDenominator_ne_zero_leviSliceRange` combines the determinant formula with `abs_weylDiscriminant_levi`. A Levi slice element regular in \(G\) has nonzero transverse denominator, so the subgroup conjugation charts apply there.
