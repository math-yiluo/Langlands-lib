# Conjugation of the complex Rankin–Selberg factors of unitarizable pairs

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryPairFactorConjugationComplex`.

## Main result

```
theorem Langlands.NormalizedIntertwining.Archimedean.unitaryPairFactorConjugationFor_complex :
    UnitaryPairFactorConjugationFor ℂ complexParameterSystem
```

This is the complex half of `UnitaryPairFactorConjugationStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointInputs`, whose Markdown
explains the statement and its sources). For irreducible admissible unitarizable blocks `b` of
`GL_n(ℂ)` and `b'` of `GL_t(ℂ)`, scalars `c`, `c'` by which `−1 ∈ U(n)`, `U(t)` act, Langlands
parameters `xs`, `ys` of `b` and `xs'`, `ys'` of `b'`, and `z ∈ ℂ`, it gives

- `conj L(z̄, ys' × ys^∨)⁻¹ = L(z, xs × xs'^∨)⁻¹` (the `denominator` of `complexLFactor` of
  `complexPairBlocks`), and
- `conj ε(z̄, ys' × ys^∨, ψ_a) = c^t c'^n ε(z, xs × xs'^∨, ψ_a)` (`complexEpsilon` with the
  constant `‖a‖₊` of `complexParameterSystem`).

The proof is unconditional: it uses only results the Library proves.

## Notation

A `ComplexCharacterData` `d` with weight `l ∈ ℤ` and exponent `t ∈ ℂ` is the character
`z ↦ (z/|z|)^l |z|^{2t}` of `ℂˣ`. In
`Langlands.Representation.Archimedean.ComplexUnitaryStandardConjugation`, `conjugateData d` has
weight `−l` and exponent `t̄` (the complex conjugate character), and `hermitianData d` has weight
`l` and exponent `−t̄` (the inverse of the conjugate, the Hermitian dual character).
`ComplexCharacterData.inverse` has weight `−l` and exponent `−t`.

## The parameter of a unitarizable module is Hermitian self-dual

`exists_hermitianIntertwiner_of_map` (namespace `Langlands.Archimedean.ComplexUnitary`). Let
`(ρ, π)` be a `(𝔤𝔩_n(ℂ), U(n))`-module on `V` with an invariant positive form `h` for which every
`π(1 ⊗ X)` is skew, and let `A ≠ 0` be an intertwiner from the standard module of `ds` (the
`U(n)`-finite principal series) to `V`. Write `cs = ds.map conjugateData` and
`hs = ds.map hermitianData`. The proof builds a nonzero intertwiner `T` from the standard module
of `ds` to that of `hs`:

1. `Λ v = (f ↦ h(A f̄, A v))` is a linear map from the standard module of `ds` to the dual of
   that of `cs`, where `f ↦ f̄` is `fromConjugateStandard ds` (pointwise conjugation); it is
   `U(n)`-equivariant for the contragredient action because `h` is invariant.
2. `hermitianPairing n ds` (module `Langlands.Representation.Archimedean.ComplexUnitaryHermitianDual`)
   is the integral pairing `Q` of the standard modules of `hs` and `cs`, whose characters
   multiply to the trivial character position by position. It is `U(n)`-equivariant, separates
   points on both sides (`exists_integralPairing_ne_zero_left` and `_right`), and its range is a
   subrepresentation of `U(n)`-finite vectors.
3. The `U(n)`-finite part of the dual of an admissible module is reached by any separating
   subrepresentation (`KFiniteDual.mem_of_separating`), so every `Λ v` is `Q g` for a unique `g`;
   `T v = g` defines `T` with `Q (T v) f = h(A f̄, A v)`.
4. `T` commutes with `U(n)` by the equivariance of `Λ` and `Q`, and with `𝔤𝔩_n(ℂ)` by
   `integralPairing_principalSeriesLie` and the skew-symmetry of `π`. If `T = 0` then
   `h(A v, A v) = Q (T v) (conjugateStandard ds v) = 0` for all `v`, so `A = 0` by
   definiteness.

`perm_hermitianData_of_map_unitarizable`. If moreover `ds` has length `n` and is
Langlands-ordered (`IsComplexLanglandsOrdered`: real parts of the exponents non-increasing), then
`hs` has non-decreasing real parts, since `Re(−t̄) = −Re t`. The Library theorem
`complexStandardOppositeOrderHom` (a nonzero intertwiner from the standard module of a
Langlands-ordered list to that of a list in the opposite order exists only if the lists are
permutations of each other) applied to `T` gives `ds.Perm (ds.map hermitianData)`. No
irreducibility of `V` is used.

## The central sign

`complexStandardRep_neg_one`: the central element `−1 ∈ U(n)` acts on the standard module of
`ds` by `∏ᵢ complexPositionCharacter ds i (−1)`, by the equivariance of the principal series
under the diagonal torus. With `prod_complexPositionCharacter` and `character_neg_one`
(`χ_d(−1) = (−1)^l`), `centralSign_eq_of_isComplexLanglandsParameter` shows that the scalar `c`
by which `−1` acts on a block with parameter `ds` is `∏_{d ∈ ds} (−1)^{l_d}`: a nonzero standard
intertwiner `A` carries the scalar of the standard module to that of the block.

## The factors

- `hermitianData_mul_inverse`: `h(x') · h(x)^{−1} = conj(x · x'^{−1})` for the blocks of
  `complexPairBlocks` (`x · x'^{−1}` has weight `l − l'` and exponent `t − t'`).
- `complexPairBlocks_perm_map_conjugateData`: if `ys ~ xs.map hermitianData` and
  `ys' ~ xs'.map hermitianData`, the blocks of `ys' × ys^∨` are, up to order, the conjugates of
  those of `xs × xs'^∨`; the two double lists are exchanged by `flatMap_map_perm_swap`.
- `conj_complexLFactor_map_conjugateData`: `conj L(z̄, conj d)⁻¹ = L(z, d)⁻¹` block by block,
  since `L(z, d)⁻¹ = Γ_ℂ(z + t + |l|/2)⁻¹` and `conj Γ_ℂ(w̄) = Γ_ℂ(w)` (`Complex.Gammaℂ_conj`).
- `conj_complexEpsilon_map_conjugateData`: `conj ε(z̄, conj d, ψ_a) = (−1)^l ε(z, d, ψ_a)` block
  by block (`conj_epsilon_conjugateData`): the factor `i^{|l|}` is conjugated to
  `(−i)^{|l|} = (−1)^l i^{|l|}`, while the character value of `conj d` at `a` and the power of
  `‖a‖` at `z̄` conjugate to those of `d` at `a` and `z`.
- `prod_sign_complexPairBlocks`: the product of `(−1)^{weight}` over the blocks of
  `xs × xs'^∨` is `(∏_{xs} (−1)^l)^{|xs'|} (∏_{xs'} (−1)^{l'})^{|xs|}`.

## Assembly

In `unitaryPairFactorConjugationFor_complex`, `complexLanglandsParameter_perm` (uniqueness of the
complex Langlands parameter, from `complexLanglandsQuotientUnique`) gives `ys ~ xs` and
`ys' ~ xs'`, and `perm_hermitianData_of_map_unitarizable` gives `xs ~ xs.map hermitianData` and
`xs' ~ xs'.map hermitianData`. By `complexPairBlocks_perm_map_conjugateData` the blocks of
`ys' × ys^∨` are, up to order, the conjugates of those of `xs × xs'^∨`; `complexLFactor_perm`
and `complexEpsilon_perm` reduce both identities to the blockwise lemmas, and the sign
`(∏_{xs} (−1)^l)^t (∏_{xs'} (−1)^{l'})^n` is `c^t c'^n` by the central-sign lemma and
`|xs| = n`, `|xs'| = t`.

## Mathematical origin

The argument is the one recorded in the Markdown of `AdjointInputs`: a unitarizable irreducible
representation is isomorphic to its Hermitian dual, its complex conjugate is its contragredient,
`L`-factors of conjugate parameters are conjugate functions, and conjugating `ψ_a` contributes
the sign `(det V)(−1)` of J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33,
Part 2 (1979), (3.4.4) and (3.6.6), printed pp. 15 and 17. The implementation replaces the
isomorphism with the Hermitian dual by the intertwiner `T` above together with
`complexStandardOppositeOrderHom`, which avoids identifying the Hermitian dual of a Langlands
quotient.
