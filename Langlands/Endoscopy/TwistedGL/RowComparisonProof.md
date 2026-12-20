# Normalized operators through row maps

`rowComparison` proves
[`RowComparisonStatement`](RowComparisonStatement.md).
`rowComparison_of_rowPairFactors` derives it from
[`RowPairFactorsStatement`](RowPairFactorsStatement.md), which
`rowPairFactors` in [`RowPairFactorsProof`](RowPairFactorsProof.md) proves.
This is the
quotient form of Steps 2 and 3 in the proof of Theorem 3.4.2 in Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §3.4,
pp. 74–76. Step 3 uses inclusions of the row images into reversed
inductions. Here we induce arbitrary maps from the original rows to
their irreducible quotients. The argument compares the unnormalized
operators and identifies the two parts of their normalizing factors
separately. Clearing denominators gives an identity even at parameters
where the fine operator might have a pole.

Notation is that of the statement. \(B\) is the outer shape, \(S\) its
refinement, \(D\) the flattened tempered blocks \(\delta_{ia}\), \(Y_i\) the
normalized twisted product of row \(i\), and \(q_i:Y_i\to J_i\) the row maps.
Put \(u(t)_{ia}=t_i+v_{ia}\) (`refinedParameter B S v`), and write \(\tau\)
for the refined permutation of the row permutation \(\sigma\)
(`refinedPermutation B S σ`).

## Products over inversions

`refinedInversionEquiv` identifies the inversions of \(\tau\) with the
triples \(((i,j),a,b)\). Here \((i,j)\) is an inversion of \(\sigma\), \(a\)
an entry of row \(i\), and \(b\) an entry of row \(j\). On such a triple
\(u(s)_{ia}-u(s)_{jb}=s_i-s_j+v_{ia}-v_{jb}\).
Suppose a function \(g_{ij}(z)\) of the row pairs is the product over
\(a,b\) of \(h_{ia,jb}(z+v_{ia}-v_{jb})\) at every inversion of \(\sigma\).
Then `prod_inversions_eq_refined` shows that for every \(c\) and \(s\) the product of
\(g_{ij}(c+s_i-s_j)\) over the inversions of \(\sigma\) equals the product of
\(h_{kl}(c+u(s)_k-u(s)_l)\) over the inversions of \(\tau\).

## Existence of a restricted presentation

This is `exists_rowRestrictedPresentation`. By `exists_refinedChamber_bound`
there is a bound \(c'\) such that \(\operatorname{Re}(s_i-s_j)>c'\) on the
inversions of \(\sigma\) forces \(\operatorname{Re}(u(s)_k-u(s)_l)>0\) on
the inversions of \(\tau\). `exists_inversionChamber` gives such a point
\(s_0\). The flattened blocks are irreducible, admissible and tempered.
[`temperedStrictHolomorphy`](../../Representation/NormalizedIntertwining/TemperedStrictHolomorphyProof.md)
proves holomorphy of normalized operators of tempered blocks at parameters
with positive real part on every inversion. At \(u(s_0)\) it gives a
normalized presentation \(P_0\) for \(\tau\) that is regular there.
The parameter map \(u\) is affine with integer coefficients
(`refinedParameter_affine`). So `RationalFamily.affineRestrict` restricts
\(P_0\) along \(u\), and `isRestrictionOf_affineRestrict` shows that the
result is a restriction of \(P_0\).

## The cleared identity

`rowComparison_cleared_eq` assumes the two conclusions of
`RowPairFactorsStatement` for the given rows. Let \(P\) be a restriction
along \(u\) of a normalized presentation \(P_0=r_\tau^{-1}U'\) for \(\tau\).
Let \(R=r_\sigma^{-1}U_J\) be a normalized presentation for \(\sigma\) on
\(J\). Here \(U'\) and \(U_J\) are unnormalized presentations, and \(r\)
denotes normalizing factors. \(P_0\) has certificates \(L',e'\) and \(R\) has
certificates \(L_J,e_J\).

**Normalizing factors.** Let \((i,j)\) be an inversion of \(\sigma\).
Every pair of entries \(a,b\) from these rows is an inversion of \(\tau\)
(`mem_refinedPermutationInversions_iff`). Thus \(e'\) there certifies the
factor of \(\delta_{ia}\times\delta_{jb}^\vee\). Apply the epsilon hypothesis
to these certificates, then `prod_inversions_eq_refined` with \(c=0\) to
identify the epsilon products. For the reciprocal L-polynomials,
`refinement_eval_inversionProduct_of_pairs` already gives the product comparison
at both \(c=1\) and \(c=0\). Split the denominator into the polynomial and
epsilon products using `normalizingDenominator_eq_poly_mul_epsilon`. This gives
\[
 \mathrm{num}_\sigma(L_J)(t)=\mathrm{num}_\tau(L')(u(t)),\qquad
 \mathrm{den}_\sigma(L_J,e_J)(t)=\mathrm{den}_\tau(L',e')(u(t))
\]
for `normalizingNumerator` and `normalizingDenominator`. These are equalities
of the two parts separately, valid at every \(t\).

**Unnormalized operators.** `exists_regular_refinedParameter_of_unnormalized`
gives a point where \(U'\) is regular along \(u\). The tempered blocks are admissible,
and admissibility passes through the twists, external tensor products and
normalized inductions defining \(Y_i\). Thus `isUnnormalizedPresentation_refinementPullback`
turns \(U'\) into an unnormalized presentation \(U_Y\) for \(\sigma\) on
\(Y\). Its value at \(t\) is \(U'(u(t))\) conjugated by the equivalences of
induction in stages, `refinementSourceEquiv` and `refinementTargetEquiv`.
[`unnormalized_inducedBlockMap_cross_eq`](../../Representation/NormalizedIntertwining/SubblockUnnormalizedComparison.md)
gives the cross identity of \(U_Y\) and \(U_J\) through the maps induced by
the \(q_i\).

**Two families.** Both sides of the identity become rational families from
\(I(Y,t)\) to \(I(\sigma J,\sigma t)\). The first family, \(R_1\), is \(P\)
precomposed with the source equivalence. It is then postcomposed with the
inverse target equivalence and the map induced by \(q_{\sigma^{-1}i}\). The
second family, \(R_2\), is \(R\) precomposed with the map induced by the
\(q_i\). Their compact charts come from `mapCompactChart` of the coefficient
evaluations, `inverseCompactChart` for the inverse target equivalence, and
`compactBlockMap`.

**On an open set.** Take the chamber where the denominators of \(U_J\) and
\(U_Y\) are nonzero. The normalizing numerator of \(\sigma\) is nonzero on
an open dense set (`isOpen_dense_normalizingNumerator`). The parameters
\(t\) with \(P_0\) regular at \(u(t)\) are dense, by the definition of a
restriction. The denominator of \(P_0\) is continuous in \(t\), so the
intersection of these sets is open and nonempty. The proof uses four identities on this open set,
namely the normalization of \(R\), the unnormalized cross identity, the
normalization of \(P_0\) at \(u(t)\) after the factor equalities above, and
the restriction relation between \(P\) and \(P_0\). Each is mapped through
the induced row maps. Multiplying the cross identity of \(R_1\) and \(R_2\) by
the nonzero product of the normalizing numerator and the three denominators
turns it into a linear combination of the four identities.

**Everywhere.** The identity theorem for rational families,
`RationalFamily.cross_eq_of_eventually_cross_eq`, extends the cross identity
of \(R_1\) and \(R_2\) from that open set to every \(t\). Composing with the
inverse source equivalence gives the cleared identity of the statement, for
every parameter and every section.

## The statement

The strict decrease of each row of exponents and the irreducible quotient
hypotheses enter through `RowPairFactorsStatement`. It supplies the shifted
products for the reciprocal L-polynomials and epsilon monomials of
\(J_i\times J_j^\vee\). Applying `rowComparison_cleared_eq` with these two
identities and combining it with `exists_rowRestrictedPresentation` gives
`rowComparison_of_rowPairFactors`. Applied to `rowPairFactors`, the proof of
`RowPairFactorsStatement`, it gives `rowComparison`, the unconditional proof
of `RowComparisonStatement` at all universe levels.
