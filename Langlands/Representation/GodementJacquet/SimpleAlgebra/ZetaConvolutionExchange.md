# Convolution exchange for simple algebra zeta integrals

The module `Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaConvolutionExchange`
proves absolute convergence and equality of the two product integrals that
compare an ordinary zeta test with a Fourier-transformed test at the
complementary exponent. Let `B` be a central simple algebra of degree `n`
over a finite extension of `ℚ_p`, with the module topology on `B` and the
Borel σ-algebras on `B` and `Bˣ`. The Fourier transform uses a nontrivial
continuous unitary additive character and a regular additive Haar measure.
The theorem takes a continuous function `f` on the units with compact scalar
support and requires convergence for `f` at `s` and its inverse pullback at
`n − s`, against all additive Schwartz–Bruhat tests. These hypotheses apply
to the cuspidal coefficients on the common strip.

## Absolute convergence

The substituted kernel `simpleZetaCrossKernel` is expressed in a variable `k`
where the coefficient is evaluated and a second unit variable. The second
variable carries a factor equal to its additive modulus, so the inner integral
of the norm is the additive integral of a product of the two test norms.
One argument of the tests is translated by multiplication by `k`. For each
`k` that inner integral is finite by compact support. Its upper bound is the
product of one test's supremum and the other test's `L¹` norm. Using the
opposite order of these bounds and scaling additive Haar gives another bound
with the reciprocal modulus of `k`.

For modulus at most one, a compact open additive cutoff equal to one on the
bounded-modulus part of the scalar cover allows the first bound to be integrated
using convergence at `s`. For modulus larger than one, apply the cutoff to the
inverse coefficient and use the reciprocal modulus bound. Multiplication by
that reciprocal modulus changes the exponent to `s − n`, which becomes `n − s`
under inversion. This gives an integrable majorant for the outer integral.

## Equality of the product integrals

The unit Haar measure is right invariant and inversion invariant. For the
ordinary test followed by the complementary Fourier test, replace the first
unit variable by `k y`. For the opposite product, replace the first variable
by `y k⁻¹`. These substitutions preserve product measure and leave the same
coefficient at `k`. After combining weights, integration in the second
variable cancels the multiplicative Haar density. The translated Fourier
exchange on the resulting additive integrals contributes the reciprocal
modulus, which balances the difference of the outer exponents `s` and `s − n`.
Fubini then gives `integral_unitMellin_convolution_exchange`.

## Origin

Godement and Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in
Mathematics 260, Springer, 1972, prove the product identity in Proposition
4.4(3), printed pp. 49–52, for division algebras and in Proposition 5.6,
printed pp. 66–67, for absolutely cuspidal coefficients. The proof above
uses the same two substitutions and Fourier exchange. It bounds the product
integrals by the two complementary one-variable convergence statements and
the compact scalar cover.
