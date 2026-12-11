# Two-sided Haar measure on the Levi slice

For an inner-type group, `isMulRightInvariant_leviSliceRange` gives right
invariance of any left Haar measure on the linear realization of the
Levi slice \(MA\cap{}^0G\).

The exponential Lie algebra of the slice is the intersection of the Lie
algebras of \(MA\) and \({}^0G\). Both are stable under the algebra
involution \(\dagger\). The restriction of the regular trace pairing is
nondegenerate because a nonzero \(X\) pairs positively with \(X^\dagger\).
Cyclicity of the regular trace proves that the pairing is preserved by
conjugation. Applying `IsExpLieAlgebra.isMulRightInvariant_of_adjointPreserves`
in the ambient units and transporting back along `leviSliceUnitsEquiv`
gives the result.
