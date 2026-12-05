# Irreducibility of the highest derivative over any nonarchimedean local field

The Prop-valued definition
`Langlands.AllFieldBZ.Derivative.GeneralLinearHighestDerivativeIrreducibility.{uF, uV} F T`
states the first assertion of Zelevinsky 1980, Theorem 8.1, over an arbitrary
nonarchimedean local field. This module states it and does not prove it.

For a local-field package `F : LocalFieldPackage.{uF}` (any characteristic) with
topological data `T`, it asserts: for every rank `N > 0`, every
`ψ : UnitaryAdditiveCharacter F.Carrier` (a continuous additive character with values in
`Circle`, nontrivial by the structure's field `nontrivial`), every smooth complex
representation `π` of `GL_N(F)` on a space in `Type (max uF uV)` with
`Representation.IsIrreducible π.representation`, and every order `k` with `0 < k ≤ N`,
if the derivative `(generalLinearDerivative T ψ N k hk).obj π` is nontrivial and every
derivative `(generalLinearDerivative T ψ N j hj).obj π` with `k < j ≤ N` is subsingleton,
then the derivative of order `k` is irreducible.

The hypotheses on `k` say exactly that `k` is the highest positive order with a nonzero
derivative: this is the highest derivative `π^{(k)}` of the source. No admissibility,
unitarity, finite-length or label hypothesis is imposed on `π`. The universes `uF` of the
field and `uV` of the representation space are independent.

The derivative is the Library's all-field normalized Bernstein–Zelevinsky functor
`Langlands.AllFieldBZ.Derivative.generalLinearDerivative` of the module
`Langlands.AllFieldBZ.Representation.Derivative.Iteration`: for `k > 0` it restricts
`GL_N` to the mirabolic subgroup `P_N`, applies `Φ⁻` `k - 1` times and then `Ψ⁻`, and lands in
representations of `GL_(N - k)`, including `GL_0` when `k = N`. `Representation.IsIrreducible`
is Mathlib's predicate that the lattice of invariant subspaces is simple.

This is the derivative of I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
reductive p-adic groups I*, Ann. Sci. ENS (4) 10 (1977), registered source
`bernstein-zelevinsky-1977-induced-i`: the functors `Ψ⁻` and `Φ⁻` and the mirabolic subgroups are
those of §§3.1–3.2, printed pp. 450–451; the derivative `Ψ⁻ ∘ (Φ⁻)^(k-1)` is §3.5, printed
p. 452; and `π^(k) = (π|_P)^(k)` with `π^(0) = π` is §4.3, printed p. 454. The normalization of
the localizations by `|det|^(-1/2)` follows §1.8(b), printed p. 444.

## Source

A. V. Zelevinsky, *Induced representations of reductive p-adic groups II. On irreducible
representations of GL(n)*, Ann. Sci. ENS (4) 13 (1980), Theorem 8.1, printed p.195, PDF
page 32 (zero-based index 31). The file is
`/home/taskhub/central-library/Zelevinsky--Induced representations of reductive p-adic groups II, irreducible representations of GL(n)--1980.pdf`
(registered source `zelevinsky-1980-induced-ii`).

Theorem 8.1 states that the highest derivative of an irreducible representation is
irreducible and then identifies its multisegment label. This statement keeps the first
assertion only and does not claim the label formula. Zelevinsky fixes "a local
nonarchimedean field `F`" (§1.1, printed p.170) with no restriction on the characteristic,
and fixes one
nontrivial additive character when defining derivatives; the statement here is asserted
for every nontrivial unitary choice of `ψ`.

The same assertion over p-adic fields is the Library's
`Langlands.Derivative.GeneralLinearHighestDerivativeIrreducibility` in
`Langlands.Representation.Derivative.GeneralLinearHighestDerivativeIrreducibilityStatement`.
That proposition is stated for the p-adic package `PadicField` and its own derivative
functors, so it does not imply this one.
