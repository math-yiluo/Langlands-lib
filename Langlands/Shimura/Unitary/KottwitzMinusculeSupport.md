# The exponents of the minuscule similitude double coset

`labelledExponent a i` is the diagonal exponent of a cocharacter `a` at
the CM label `i`, and `exponentPositions a i` is the set of positions where
it is one. `IsMinusculeExponent nfun a` says that `a` has multiplier exponent
one, binary labelled exponents, and `nfun i` ones at every label `i`.

`phi_support_exponent` shows that every coset in the support of the test
function `D.phi` has a minuscule Iwasawa exponent. That exponent is fixed by
the power `localDegree p θ nfun * j` of the Frobenius permutation. A point
in the double coset is integral and so is `p` times its inverse
(`phi_orders`), which bounds each diagonal exponent between zero and one. The
determinant valuation of each CM matrix factor gives the number of ones.
Frobenius invariance comes from the semilinear action of geometric Frobenius
on the chart coordinates (`GeometricChart.coordinatesOver_frobenius`).
`positive_size_of_sphericalBaseChange` shows that the uniqueness of
Iwasawa exponents forces positive matrix size. Otherwise the identity and
`D.representative` would give the same coset multiplier exponents zero and
one.

`exists_minusculePoint` proves the converse. Every Frobenius-fixed
minuscule exponent is the exponent of a cocharacter point in the support.
At each label, the increasing bijections match the positions of each of the
two valuations in the given exponent to those of the Hodge point. Monotonicity
on both classes of positions characterizes the resulting permutation
uniquely. Conjugation of labels reverses the order and exchanges the
classes, which preserves this characterization. Frobenius preserves the
classes. Hence the permutation matrices descend to the coefficient extension
(`GeometricChart.exists_coordinatesOver_eq`) and preserve the similitude
involution, and both they and their inverses are integral. Their
conjugates of `D.representative` are the diagonal representatives, in the
inert factors as well. `exists_frameBasisWeight_iff_isMinuscule`
identifies the minuscule exponents with the weights `frameBasisWeight T`
of the exterior basis.

The diagonal double coset is the one of `f_μ` in Kottwitz (1984), Theorem
2.1.3, whose minuscule weights form a single Weyl orbit by §2.3. The
matrix and multiplier coordinates are those of the ordinary similitude
group and the Hodge point in `KottwitzLocalTestDatum`.
