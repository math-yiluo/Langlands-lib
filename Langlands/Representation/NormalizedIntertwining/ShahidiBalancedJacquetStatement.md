# Analytic two-block Jacquet functionals on the balanced line

## Setting

Fix a p-adic field `F` with its canonical topology and positive ranks
`m + 1` and `n + 1`. Let `A` and `B` be smooth representations of
`GL_{m+1}(F)` and `GL_{n+1}(F)` that are of Whittaker type for the standard
character of `ψ`, in the sense of `RankinSelberg.IsOfWhittakerType`. Such a
representation is admissible, finitely generated, and its space of standard
Whittaker functionals is one-dimensional. This is the class of
representations of Whittaker type in Jacquet–Piatetski-Shapiro–Shalika
(1983), (2.1). The blocks need not be irreducible. The additive character
`ψ` is a continuous nontrivial unitary character of `F` (a
`UnitaryAdditiveCharacter`), of arbitrary conductor. Fix nonzero standard
Whittaker functionals `ℓ₀` of `A` and `ℓ₁` of `B`, and an additive Haar
measure `μ` on the `(n + 1) × (m + 1)` matrices, the coordinates of the
exchanged unipotent radical.

For `z ∈ ℂ` let `I(z)` be `shahidiSource`: the normalized induction of
`A |det|^{z/2} ⊗ B |det|^{-z/2}` from the standard parabolic with Levi
`GL_{m+1} × GL_{n+1}`.

## Statement

`BalancedShahidiJacquetAnalyticStatement` asserts that there is a family
`J(z)` of standard Whittaker functionals on `I(z)`, with `ℓ₀`, `ℓ₁` and `μ`
fixed for all `z`, such that:

1. On the submodule `twoBlockCellSubmodule` of sections supported in the open
   cell whose restriction to the cell representatives has compact support,
   `J(z)` is Shahidi's Jacquet integral. That is the integral over `μ` of
   `ℓ₀ ⊗ ℓ₁` applied to `f(w_{m,n} u(X))`, against the conjugate of the
   standard character, as in `Shahidi.jacquetIntegrand`.
2. Let `f` be a flat family: a section `f(z)` of `I(z)` for each `z` whose
   values on the maximal compact subgroup `GL_{m+n+2}(O_F)` do not depend on
   `z` (`IsFlatShahidiSourceFamily`). Then `z ↦ J(z)(f(z))` is analytic at
   every complex `z`.
3. Some flat family `f` satisfies `J(z)(f(z)) = 1` for every `z`.

## Sources and derivation

The integrand is Shahidi's Jacquet integral, Shahidi (1984), equation (0.2)
on printed p. 72. There `π₁` and `π₂` are irreducible admissible generic,
and the character has largest trivial fractional ideal `O_F`
(pp. 70–72). After (1.1) on printed p. 78, a section of `I(s, π)` splits as
`f₁ + f₂`, with `f₁` compactly supported modulo `P` in the open cell and the
integral of `f₂` over every sufficiently large compact open subgroup equal to
zero. So the integral over the radical can be taken over a sufficiently large
compact open subgroup, depending on the section. The statement keeps the
cell integral of (0.2) on the cell submodule and asks for a Whittaker
extension. For a fixed parameter the Library's
`Whittaker.twoBlockJacquetFunctionalExtension` provides one.

Clauses 2 and 3 are derived and have no single source. Analytic dependence
on the parameter of Jacquet's Whittaker functional is Shahidi (1981),
Proposition 3.1 (printed p. 332): for non-archimedean `F` the integral
converges and is entire in the parameter. Shahidi (1983), Lemma 2.2 (printed
p. 278), shows polynomial dependence in `q^{±s}` by averaging over one
compact open subgroup chosen uniformly in the parameter. The statement
extends this to the broader class above, with flat families in the compact
model as the sections of fixed shape.

The value-one family of clause 3 uses one compact open neighbourhood of zero
in the integral rectangular matrices on which the Jacquet character is
trivial. At one parameter, take a section supported in the cell whose
restriction to the representatives over this neighbourhood is a constant
tensor with nonzero contraction by `ℓ₀ ⊗ ℓ₁`, and zero elsewhere. Transport
through the compact model gives a flat family. Its restriction to the cell
does not change, because the representatives over the neighbourhood lie in
`GL_{m+n+2}(O_F)`. One scalar rescaling therefore gives value one at every
parameter for the fixed measure `μ`.
