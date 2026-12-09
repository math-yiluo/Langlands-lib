# Levi central annihilators on finite central coverings

`CoverLeviCenterComparisonStatement` gives a finite Harish-Chandra projection between the archimedean enveloping centers for a parabolic subgroup and its Levi in a connected reductive group. For every smooth covering function invariant on the left under the continuous adelic lift of the unipotent radical, the central derivative at the identity equals the derivative given by the corresponding projected Levi operator mapped into the ambient enveloping algebra.

Restrict a slice at the identity to the lifted infinite adelic radical. Left invariance makes that restriction constant as a germ, so radical Lie generators kill the value at the identity. All enveloping derivatives preserve left invariance. Consequently the positive right ideal of the parabolic tangent grading kills the value. The congruence in Harish-Chandra projection gives equality of the two evaluations.

`CoverLeviCenterAnnihilationStatement` applies this comparison to a cofinite ambient central annihilator. The ideal its image generates in the Levi center is cofinite by finiteness of the projection. Its image in the ambient enveloping algebra annihilates the value at the identity. Products by Levi central elements still kill the value because ambient enveloping derivatives preserve the original central ideal.

`coverConstantTerm_leviCenterAnnihilation` applies this result to a constant term over a compact rational quotient. Differentiation commutes with the constant term, and right translations preserve the same ambient central ideal. The resulting single Levi ideal works for the constant term after every right translation.
