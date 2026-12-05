# Integrating the Harris unitary product test

The module `Langlands.Shimura.Unitary.HarrisUnitaryProductTest` gives the operator
identity for the real product tests used in the proof of Clozel's Proposition 4.11.
The test on the product of the real groups in (4.17) and (4.20) is formed from the
test at the distinguished place and the tests at the compact real places.
The factorization here follows from the factor decomposition and Bochner integration.

Let `G` be the group of the Harris matrix involution, `A` its factor at the
distinguished index `d`, and `C` the compact complement. The results hold for
all matrix sizes `n : ℕ`. For `n ≥ 1`, the factor `A` is `U(n − 1, 1)` with
maximal compact `K₁ = U(n − 1) × U(1)`. It is noncompact for `n ≥ 2`.
The factors in `C` are `U(n)`. At `n = 0` all groups are trivial.

`harrisUnitaryProductEquiv` is the topological group isomorphism
`A × C → G` given by multiplication of the included factors. Its inverse
is the projection to `A` together with the complementary part extracted
by dividing by the image of that projection. The factors commute, which
gives multiplicativity. The projection is continuous on the matrix entries
of a unit and its inverse. The complement is continuous by the group operations.

`harrisUnitaryProductTest` transports the function `(a,c) ↦ f(a)χ(c)` to `G`,
with `f` continuous and compactly supported and `χ` continuous. Its support
lies in the image of the product of the closed support of `f` and `C`.
`harrisUnitaryProductHaar` pushes forward the product of the two supplied
measures. `isHaarMeasure_harrisUnitaryProductHaar` proves that this is Haar
when the factor measures are Haar, with the normalization given by that product.

For a jointly continuous Hilbert space action `σ`, the compact support of
the product test makes its weighted orbits Bochner integrable.
`integral_harrisUnitaryProductTest` changes variables along the product
isomorphism and applies Fubini. In the inner integral the identity
`σ(ac) = σ(a)σ(c)` allows the bounded operator `σ(a)` and the scalar `f(a)`
to pass through the integral. The resulting operator averages against `χ`
on `C` and then integrates against `f` on `A`.

`exists_harrisUnitaryFactorTestOperator` constructs the bounded operator
for `f` when the action is unitary, using the scalar `L¹` norm bound for an
integrated isometric action. `exists_factorTestOperators_of_hasTrace_productTest`
then identifies the trace witness for the product test with its compact average
followed by this operator, with the same trace.

Source. Laurent Clozel, *Représentations galoisiennes associées aux
représentations automorphes autoduales de GL(n)*, 1991, proof of
Proposition 4.11, equations (4.17) and (4.20), printed pp. 129–130.
