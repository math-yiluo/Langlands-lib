# The Langlands parameter of a unitarizable `(𝔤𝔩_n(ℝ), O(n))`-module is Hermitian

This file defines the Hermitian dual of a real block, keeping the weight of an induced
block, and states that the Langlands parameter of an irreducible unitarizable
`(𝔤𝔩_n(ℝ), O(n))`-module is stable under it up to order.

## `realHermitianBlock`

`Langlands.Archimedean.realHermitianBlock : RealBlock → RealBlock` acts on real blocks by

- `sgn^ε |·|^t ↦ sgn^ε |·|^{-t̄}` on a character of `GL_1(ℝ)`: it is the Library's
  `realHermitianDualBlock` (the inverse character, followed by conjugation of the
  exponent), which keeps the parity `ε`;
- the block induced from `(z/|z|)^m |z|^{2t}` goes to the block induced from
  `(z/|z|)^m |z|^{-2t̄}`: it is `.induced (ComplexUnitary.hermitianData d)`, and
  `ComplexUnitary.hermitianData` (the inverse of the complex conjugate character) keeps the
  weight `m` and replaces the exponent `t` by `-t̄`.

These are the Hermitian duals (complex conjugates of the contragredients) of the
character `sgn^ε |·|^t` and of the twisted discrete series `D_m ⊗ |det|^t` of `GL_2(ℝ)`;
the latter is `D_m ⊗ |det|^{-t̄}` because `D_m` is unitary. `realHermitianDualBlock`
applied to an induced block would also negate the weight, giving the same `GL_2(ℝ)`
representation in the other sign convention for the weight; `realHermitianBlock` keeps a
positive weight positive. Both kinds of block have their real exponent negated, so the
Hermitian duals of a list in Langlands order are in Langlands order after reversal.

## Statement

`Langlands.Archimedean.RealUnitaryLanglandsParameterHermitianStatement`: let `(ρ, π)` be a
`(𝔤𝔩_n(ℝ), O(n))`-module (`IsRealGKModule`) on a complex vector space `V` that is
irreducible (`IsIrreducibleGKModule`), admissible (`IsAdmissibleGKModule`) and
unitarizable (`IsRealUnitarizableGKModule`: there is an `O(n)`-invariant positive definite
Hermitian form for which every real matrix acts skew-adjointly). Let `ds` be a list of
real blocks of total rank `n` (`realRank`), in Langlands order (`IsRealLanglandsOrdered`:
the real parts of the block exponents do not increase), every induced block having
strictly positive weight, and let `A` be a nonzero `(𝔤, K)`-intertwiner
(`IsRealStandardIntertwiner`) from the `O(n)`-finite functions of
`realStandardModule n ds` to `V`. Then `ds` is a permutation of
`ds.map realHermitianBlock`.

The statement quantifies over the universe `uV` of `V`. Its hypotheses on `ds` are those
of `IsRealLanglandsParameter`, the parameter relation of `realParameterSystem`, and the
unitarizability hypothesis is that system's `IsUnitarizable`, for the `O(n)`-finite
functions of a block of `GL_n(ℝ)`.

## Sources

No source states the proposition in this form; it is derived below from the Langlands
classification of `GL_n(ℝ)`:

- Badulescu–Renard, *Unitary dual of GL(n) at archimedean places and global
  Jacquet–Langlands correspondence* (source `badulescu-renard-2010-unitary-dual`),
  Theorem 3.3, pp. 1124–1125: for data `d = (d_1, …, d_l)` of essentially square
  integrable representations in standard order (non-increasing exponents), (i) the
  product `d_1 × ⋯ × d_l` has a unique irreducible quotient `Lg(d)`, which is also the
  unique subrepresentation of `d_l × ⋯ × d_1`, and (iii) `d ↦ Lg(d)` is a bijection from
  the data up to order onto the irreducible representations.
- Knapp, *Local Langlands Correspondence: The Archimedean Case* (source
  `knapp-1994-archimedean-llc`), Theorem 1 (a), (c), p. 400: the unique irreducible
  quotient `J(σ_1, …, σ_r)` of a standard module and its determination by the data up to
  permutation. The positive weights are Knapp's convention `l = μ - ν > 0` in (3.3),
  p. 402, and Theorem 2, p. 403, is the resulting bijection with semisimple
  representations of the Weil group of `ℝ`. Knapp's condition (2.5) is printed with
  factors `n_j⁻¹`; the Library's `IsRealLanglandsOrdered` is the chamber condition
  `Re t_1 ≥ ⋯ ≥ Re t_r`, as explained in the Markdown of
  `Langlands.Representation.Archimedean.RealGenericParameterReduction`.
- Mœglin, *Representations of GL(n) over the real field* (source
  `bailey-knapp-1997-pspm61`), Theorem 10a, p. 164: the same classification, with data
  unique up to permuting blocks of equal real exponent.

## Derivation

A nonzero intertwiner into the irreducible module `(ρ, π)` is surjective, so `(ρ, π)` is
the Langlands quotient `Lg(d)` of the data `d = ds`. The Hermitian dual of the quotient
map `d_1 × ⋯ × d_l → Lg(d)` embeds the Hermitian dual `Lg(d)^h`, which is irreducible,
into `d_1^h × ⋯ × d_l^h`, since Hermitian duality commutes with normalized parabolic
induction. Hermitian duality negates the real parts of the exponents and keeps the
weights, so `d' = (d_l^h, …, d_1^h)` is in standard order, and by (i) `Lg(d)^h` is the
unique subrepresentation `Lg(d')` of `d'_l × ⋯ × d'_1 = d_1^h × ⋯ × d_l^h`. An invariant
positive definite Hermitian form on `(ρ, π)` gives a nonzero intertwiner of `(ρ, π)` into
its Hermitian dual, which is irreducible, hence an isomorphism; so `Lg(d) ≅ Lg(d')`, and the uniqueness (iii) (Knapp's Theorem 1(c)) gives
that `d` and `d'` agree up to order. As `d'` is the reversal of `ds.map realHermitianBlock`,
`ds` is a permutation of `ds.map realHermitianBlock`.

This file defines `realHermitianBlock`, states the proposition and does not prove it.
