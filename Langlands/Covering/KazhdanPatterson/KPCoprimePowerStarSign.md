# The quadratic star sign for coprime powers tending to one

The unit calculation uses the sign in Kazhdan–Patterson, *Towards a
generalized Shimura correspondence* (1986), Theorem 2.1 (v). The lemma
`valuation_one_add_eq_one_of_even` applies the valuation comparison for
coprime powers at exponent two. For a residue order coprime to an even
integer and with two a valuation unit, \(1-x^2\) and \(1-x\) have equal
valuation. Their factorization proves the unit property of \(1+x\) by
cancellation when \(x\ne 1\). The case \(x=1\) uses the hypothesis on two.

The tame Hilbert norm-residue formula gives one on a pair of valuation
units because their tame symbol is one. The order-two comparison of Hilbert
symbols then gives the same conclusion for the quadratic Hilbert symbol.

`HasUnitPairwiseSums` records that all sums of two entries, with repeated
entries allowed, have norm one in the given normed field.
To prove `kpStarSign_eq_one_of_tendsto_coprime`, diagonalize the regular
semisimple \(g^n\) over its splitting field. Since \(g\) commutes with
\(g^n\), the same basis diagonalizes \(g\). Continuity of conjugation and
matrix entry evaluation gives the convergence of the coprime powers of
each eigenvalue and each ratio of eigenvalues. Apply the valuation lemma
to the ratios to obtain the unit property for the pairwise sums.

For each irreducible factor \(P\) of the characteristic polynomial, embed
its root field into the splitting field. The spectral norm is preserved
because the embedding preserves minimal polynomials over the base field.
If \(x\) is the corresponding eigenvalue and \(\chi\) the characteristic
polynomial, then the factors of \(\chi(-x)\) are negatives of the pairwise
sums involving \(x\), including \(-2x\). Both entries of the quadratic
symbol in the root field are therefore valuation units. The same holds for
the second entry of \((-1,R(g))_F\) since \(R(g)\) is a product of pairwise
sums over the splitting field. This gives the sign one in the formula of
Theorem 2.1 (v).

`kpHeckeIntegralIdentity_integralUnit_of_tendsto_coprime_of_even`
applies this computation at an integral conjugate of \(g\). The determinant
is an integral unit, so the tame Hilbert formula gives a trivial
determinant correction also for the inverse convention. The corrected
star lift is the split lift of the power there. Together with equality of
the Weyl factors this proves the even-degree orbital identity for the
integral unit test functions under the coprime-powers hypothesis.
