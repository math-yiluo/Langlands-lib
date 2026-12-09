# The cocycle of completed root factors for Kazhdan–Patterson intertwining

The scalar multiplier from the intertwining integral to the normalized operator is the
product of completed \(L\)-function ratios over the inversions of a permutation. The ratios
are the reciprocals of the scalar factors in the formula for \(I_w\) in Kazhdan and Patterson,
*Metaplectic forms*, Proposition II.1.2 and p. 112.

The two orientations of a root give inverse Hecke characters. The proof compares the two
root-power evaluations using a common lift of the coroot, with the idele inverted when the
orientation changes. The quotient of the sign lifts projects to the coroot at \(-1\). Its
commutator contributes the identity after raising to \(n(n-1)/2\), by the same-coroot
commutator property. This property holds on the Weil-symbol cover by
`kpWeil_commutatorElement_coroot_pow_eq_one`. Thus a completed function for the opposite
root can serve as the completed function for the inverse character. The arrays for a
Weyl-conjugate inducing character are obtained by pulling back the two root indices.

`KPIntertwiningNormalizationScalarCocycle` states the scalar product identity at parameters
where all ordered-root completed values are analytic and nonzero. The ratio for \((i,j)\) is
\(\Lambda_{ij}(1+n(\nu_i-\nu_j))/\Lambda_{ji}(1+n(\nu_j-\nu_i))\).
Reversing the root interchanges the numerator and denominator,
so every inversion cancelled in a product of permutations contributes a pair of reciprocal
ratios. The inversion product lemma then proves the identity for any pair of permutations.
For completed functions the simultaneous regularity set is open and dense. In the proof of
density, the line in direction \(k\mapsto k\) has nonzero slope for every ordered root, and
the finitely many completed values on that line are analytic and nonzero for all sufficiently
small nonzero displacements.
