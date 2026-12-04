# Proof of the splitting of Eisenstein constant terms on a dense imaginary domain

`eisensteinGenericConstantTermParts` proves `EisensteinGenericConstantTermPartsStatement`.
`relativeEisensteinGenericImaginaryContinuation` supplies the individual continuations, with
presentation independence from `relativeSeries_congr`. When the two parabolics coincide,
`twist_relativeSeries_of_eq` identifies the relative sum with the twisted inducing form.
For each nested summand, its open dense imaginary trace pulls back under the real Weyl
equivalence. The intersection over the finite set of nested summands gives the common
source domain `good`.

At a point of `good` with imaginary parameter in `DE ∩ DM`, the relative summands are
automorphic on the outer parabolic, so the main part is automorphic there. The remainder
is the difference of the full constant term and that main part. For each nested pair
of standard parabolics, `eisensteinPartsRegularExpansionFromRegularAgreement` gives finite
lists of affine Bruhat labels in the regular region.
`eisensteinPartsConstantTermMeromorphyOnCommonDomain` applies
`relativeEisensteinConstantTermMeromorphy` to give holomorphy of both continued constant terms
at the chosen parameter. There,
`automorphicExponentDecomposition` supplies an initial finite exponent decomposition and
`polynomialOrbitRegularContinuation` specializes the regular labels with their degree and
multiplicity budget.

The real part of each specialized label is independent of the imaginary parameter.
`bruhatLabelRealPart` gives a nonpositive combination of simple roots for each such label.
If the form attached to a remainder label vanished, every transported simple root of the
source Levi would lie in the root lattice of the smaller parabolic. Its inclusion into
the outer parabolic would then contradict the remainder condition. `bruhatSlopeContraction`
and `exists_nat_bound` applied to the finitely many offsets give a radius of the form
`‖λ‖ + kb`. The finite union of the real-part sets and `exists_common_budget` give bounds
for all nested pairs with one choice of `kb`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
Clay Math. Proc. 13 (2011), pp. 309–331. The regular constant-term expansion is Proposition 4
on p. 321. The main sum, remainder labels, and sign assertion are (12), (13), and Lemma 6
on p. 322. The uniform exponent bounds are Corollary 2 on p. 323.
[Generic splitting statement](AdelicEisensteinGenericConstantTermPartsStatement.md)
