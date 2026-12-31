# Unitary principal series of complex even special orthogonal groups

`evenPrincipalSeriesIrreducible` proves `EvenPrincipalSeriesIrreducibleStatement`
for every natural number $m$. The group is the determinant-one group for
the split symmetric form in dimension $2m+2$ over $\mathbb C$. The result
includes singular unitary characters and the torus in dimension two.
For the semisimple cases $m\ge 1$ see N. R. Wallach, *Cyclic vectors and
irreducibility for principal series representations* (1971), Theorem 4.1,
p. 112. The dimension-two torus lies outside the semisimple hypothesis
of that theorem.

The proof applies `ParabolicPair.isIrreducible_complexPrincipalSeries` from
`CompactInducingParameter` to the given upper triangular Borel.
The form is bilinear and its Gram matrix is symmetric,
so `evenComplexStructure` and `evenSO_connectedSpace` supply the compatible
complex structure and connectedness. Diagonality of the Levi implies
`evenBorel_minimal` and `evenBorel_zeroLevi_abelian`. The character on the
zero Levi is `evenInducing`, continuous by `continuous_evenInducing`. For
unitary data `evenExponent_re` gives the purely imaginary split exponent
required by the criterion. The resulting normalized induction is exactly
`evenPrincipalSeries`.

The compact highest weight comparison in `DiagonalPrincipalTest` uses a
regular perturbation of a coroot direction. The inducing data themselves
are unchanged. This distinction allows roots to vanish on the parameter,
and the comparison works when there are no roots. No change of inducing
character by a signed permutation is needed. In particular there is no use
of an odd number of coordinate inversions in the connected Weyl group.
