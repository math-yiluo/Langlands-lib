# Determinant slices of parahoric orders

For a block shape \(B\) and a nonzero scalar \(a\),
`parahoricOrderSlice B a` consists of the invertible matrices in the
block-triangular order of \(B\) with determinant of the same valuation
as \(a\). The entry conditions define a clopen subset of the matrix
space. The determinant condition is clopen and forces invertibility.
The slice in matrix space is a closed subset of the compact set of
integral matrices. The embedding of the general linear group into
matrix space gives compactness of the slice in the group topology.

`parahoricOrderSliceTest` is the indicator of the slice multiplied
by the index of the parahoric in the standard maximal compact
subgroup. At positive rank the test is invariant on both sides by
the parahoric. Multiplication by a parahoric element preserves the
order and the determinant valuation, and multiplication by its inverse
gives the reverse implication.

`ParahoricOrderSliceOrbitalShiftStatement` uses
\(\gamma=\eta(1+z)\) with \(\eta\) congruent to \(1\) modulo the maximal
ideal and \(\det\gamma\) of valuation one in multiplicative notation.
The centralizers of \(\gamma\) and \(z\) coincide. After transporting
the quotient measure through that equality, the determinant-weighted
orbital integral of the slice test at \(z\) equals that of the zero
rotation test at \(\gamma\). The index agrees for the two tests.
When the character is trivial on the centralizer the proof applies
`weightedOrbitalIntegral_parahoric_eq`. Otherwise both integrals
vanish by the definition of `kappaOrbitalIntegral`.

The slice test is Waldspurger's full determinant restriction \(1_N f_B\)
from I.6 and IV.2 (pp. 854 and 862), where \(N\) is the order of \(a\).
When the maximal compact subgroup has Haar mass one, the index is
the reciprocal of the parahoric mass. The trace in V.12 (p. 878) further
restricts the test to elements whose eigenvalues all have the same
valuation. This condition holds on the elliptic orbit in VII.5,
where equation (3) (p. 890) uses the full determinant restriction.
[Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires*](https://doi.org/10.4153/CJM-1991-049-5)
