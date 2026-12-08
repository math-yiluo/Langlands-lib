# Conjugation of the real Rankin–Selberg factors of unitarizable pairs

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryPairFactorConjugationRealReduction`.

## Main result

```
theorem Langlands.NormalizedIntertwining.Archimedean.unitaryPairFactorConjugationFor_real_of
    (hU : RealLanglandsQuotientUniqueStatement.{0})
    (hH : RealUnitaryLanglandsParameterHermitianStatement.{0}) :
    UnitaryPairFactorConjugationFor ℝ realParameterSystem
```

This derives the real half of `UnitaryPairFactorConjugationStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointInputs`, whose Markdown
explains the statement and its sources) from two propositions about `GL_n(ℝ)`, taken as
hypotheses:

- `RealLanglandsQuotientUniqueStatement` (module
  `Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueStatement`): two
  Langlands-ordered positive-weight parameters whose standard modules map nonzero into the same
  irreducible admissible `(𝔤𝔩_n(ℝ), O(n))`-module are permutations of each other (Knapp 1994,
  Theorem 1 (a), (c); proved in the Library as `realLanglandsQuotientUnique`);
- `RealUnitaryLanglandsParameterHermitianStatement` (module
  `Langlands.Representation.Archimedean.RealUnitaryHermitianParameterStatement`): the parameter
  `ds` of an irreducible admissible unitarizable module satisfies
  `ds.Perm (ds.map realHermitianBlock)`, where `realHermitianBlock` sends `sgn^ε |·|^t` to
  `sgn^ε |·|^{−t̄}` and the block induced from `(z/|z|)^l |z|^{2t}` to the block induced from
  `(z/|z|)^l |z|^{−2t̄}`.

Both are used at universe `0`, the universe of the `K`-finite vectors of a `Block ℝ n`. The
module itself proves `unitaryPairFactorConjugationFor_real_of` from these hypotheses and does not
prove the two propositions.

## Blocks with the same factors

A real block `x` is a character `sgn^ε |·|^t` (rank 1) or the block induced from the character
`(z/|z|)^l |z|^{2t}` of `ℂˣ` (rank 2). `realBlockKey x` is `(ε, t)` in the first case and
`(|l|, t)` in the second.

- `lFactor_eq_of_key_eq` and `coe_epsilon_eq_of_key_eq`: the `L`-factor and the `ε`-factor of a
  block depend only on its key. For an induced block the weight enters the factors only through
  `|l|`; for the sign of `a` this is `sign_zpow_eq_pow_natAbs`, and
  `coe_character_realToComplex` rewrites the determinant character accordingly.
- `prod_map_eq_of_perm_map`: if `f` factors through `key` and `xs.map key ~ ys.map key`, then
  `∏ f(xs) = ∏ f(ys)`. This lets the factors of a list of blocks be compared through the keys,
  since the blocks of the two sides of the identities agree only up to the sign of the weights
  of induced blocks.

## Conjugation of the factors of a block

`realBlockConjExponent` (module `Langlands.Representation.Archimedean.RealStandardConjugation`)
replaces the exponent `t` of a block by `t̄`. `realBlockSign x` is `(−1)^ε` for `sgn^ε |·|^t` and
`(−1)^{|l|+1}` for an induced block; it is `det x(−1)`.

- `conj_lFactor_denominator_conjExponent`: `conj L(z̄, x̄)⁻¹ = L(z, x)⁻¹`, from
  `conj Γ_ℝ(w̄) = Γ_ℝ(w)` and `conj Γ_ℂ(w̄) = Γ_ℂ(w)`.
- `conj_epsilon_conjExponent`: `conj ε(z̄, x̄, ψ_a) = realBlockSign x · ε(z, x, ψ_a)`. The
  constant, the determinant character at `a` and the power of `|a|` at `z̄` conjugate to those of
  `x` at `z` (`conj_abs_cpow`), and the factor `i^ε` or `i^{|l|+1}` conjugates to
  `(−1)^ε i^ε` or `(−1)^{|l|+1} i^{|l|+1}`.

## The blocks of the pair

- `key_tensor_hermitian`: for blocks `x`, `x'`, the keys of the blocks of
  `h(x') ⊗ h(x)^∨` (with `h = realHermitianBlock` and `^∨ = dualBlock`) are, in order, the keys of
  the exponent conjugates of the blocks of `x ⊗ x'^∨`. This is checked in the four cases
  character/induced for `x` and `x'`; for two induced blocks the weights `l − l'` and `l + l'`
  of the two blocks of the tensor product may change sign, which the key ignores.
- `key_realPairBlocks_hermitian`: summing over the pairs (and exchanging the order of the two
  `flatMap`s by `flatMap_flatMap_perm_swap`), the keys of `realPairBlocks (h xs') (h xs)^∨` are,
  up to order, the keys of the exponent conjugates of `realPairBlocks xs xs'^∨`.
- `prod_sign_tensor`, `prod_sign_flatMap_tensor`, `prod_sign_realPairBlocks`: the product of
  `realBlockSign` over the blocks of `xs × xs'^∨` is
  `(∏_{xs} sign)^{rank xs'} · (∏_{xs'} sign)^{rank xs}`. For a single pair this is
  `sign(x)^{rank x'} sign(x')^{rank x}`, checked case by case with `((−1)^k)² = 1`.

`conj_realPairLFactor_hermitian` and `conj_realPairEpsilon_hermitian` combine these: if
`ys ~ xs.map realHermitianBlock` and `ys' ~ xs'.map realHermitianBlock`, then
`realPairBlocks_perm` and `key_realPairBlocks_hermitian` match the keys of the blocks of
`ys' × ys^∨` with those of the exponent conjugates of the blocks of `xs × xs'^∨`;
`prod_map_eq_of_perm_map` transfers the products, and the blockwise conjugation lemmas give

- `conj L(z̄, ys' × ys^∨)⁻¹ = L(z, xs × xs'^∨)⁻¹`, and
- `conj ε(z̄, ys' × ys^∨, ψ_a) = (∏_{xs} sign)^{rank xs'} (∏_{xs'} sign)^{rank xs} ε(z, xs × xs'^∨, ψ_a)`,

for every constant `C > 0` in the `ε`-factor.

## The central sign

`prod_range_realPositionCharacter_neg_one`: the characters `realPositionCharacter ds i` of the
diagonal positions of `ds` multiply at `−1` to `∏_{ds} realBlockSign`: a character block
contributes `sgn(−1)^ε = (−1)^ε`, an induced block contributes
`realInducedFirstCharacter d (−1) · realInducedSecondCharacter d (−1) = (−1)^{|l|+1}`.
`realStandardRep_neg_one`: `−1 ∈ O(n)` acts on the `O(n)`-finite functions of the real standard
module by this product, since these functions lie in the principal series of the position
characters. `centralSign_eq_of_isRealLanglandsParameter` transports the scalar through a
nonzero standard intertwiner: the scalar `c` by which `−1` acts on a block with real parameter
`ds` is `∏_{ds} realBlockSign`.

## Assembly

`realLanglandsParameter_perm_of_unique` and `perm_realHermitianBlock_of_unitarizable` apply the
two hypotheses to the `K`-finite vectors of a block (`isRealGKModule_kFinite`). In
`unitaryPairFactorConjugationFor_real_of` they give `ys ~ xs`, `ys' ~ xs'`,
`xs ~ xs.map realHermitianBlock` and `xs' ~ xs'.map realHermitianBlock`. The `L`-identity is
`conj_realPairLFactor_hermitian`; the `ε`-identity is `conj_realPairEpsilon_hermitian` with the
constant `√‖a‖₊` of `realParameterSystem`, where `rank xs = n`, `rank xs' = t` and the two sign
products are `c` and `c'` by the central-sign lemma.

## Mathematical origin

The argument is the one recorded in the Markdown of `AdjointInputs`: a unitarizable irreducible
representation is isomorphic to its Hermitian dual, `L`-factors of conjugate parameters are
conjugate functions, and conjugating `ψ_a` contributes the sign `(det V)(−1)` of J. Tate,
*Number theoretic background*, Proc. Sympos. Pure Math. 33, Part 2 (1979), (3.4.4) and (3.6.6),
printed pp. 15 and 17. In terms of the Library's lists of blocks, Hermitian duality is
`realHermitianBlock`, and the sign `(det V)(−1)` for `V = φ ⊗ φ'^∨` is the product of
`realBlockSign` over the blocks of the pair.
