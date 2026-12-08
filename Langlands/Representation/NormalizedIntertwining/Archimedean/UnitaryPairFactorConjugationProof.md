# Conjugation of the archimedean pair factors of unitarizable pairs

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryPairFactorConjugationProof`.

## Main result

```
theorem Langlands.NormalizedIntertwining.Archimedean.unitaryPairFactorConjugation :
    UnitaryPairFactorConjugationStatement
```

`UnitaryPairFactorConjugationStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointInputs`, whose Markdown
explains the statement and its sources) is the conjunction of
`UnitaryPairFactorConjugationFor ℝ realParameterSystem` and
`UnitaryPairFactorConjugationFor ℂ complexParameterSystem`. For irreducible admissible
unitarizable blocks `b` of `GL_n(F)` and `b'` of `GL_t(F)`, on whose `K`-finite vectors `-1`
acts by scalars `c` and `c'`, and for Langlands parameters `xs`, `ys` of `b` and `xs'`, `ys'` of
`b'`, it says that for every `z ∈ ℂ` the conjugate of `L(z̄, b' × b̃)⁻¹`, computed from `ys'` and
`ys`, is `L(z, b × b̃')⁻¹`, computed from `xs` and `xs'`, and that the conjugate of
`ε(z̄, b' × b̃, ψ_a)` is `c^t c'^n ε(z, b × b̃', ψ_a)`.

## Proof

The module first proves the reduction

```
theorem Langlands.NormalizedIntertwining.Archimedean.unitaryPairFactorConjugation_of_hermitian
    (hH : RealUnitaryLanglandsParameterHermitianStatement.{0}) :
    UnitaryPairFactorConjugationStatement
```

as the pair of the two halves:

- the real half is `unitaryPairFactorConjugationFor_real_of` (module
  `UnitaryPairFactorConjugationRealReduction`), applied to `realLanglandsQuotientUnique` at
  universe `0` (module `Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueProof`,
  the uniqueness of the Langlands data of `GL_n(ℝ)`) and to the hypothesis `hH`, the Hermitian
  symmetry `ds.Perm (ds.map realHermitianBlock)` of the Langlands parameter of a unitarizable
  irreducible admissible `(𝔤𝔩_n(ℝ), O(n))`-module
  (`RealUnitaryLanglandsParameterHermitianStatement`, module
  `Langlands.Representation.Archimedean.RealUnitaryHermitianParameterStatement`);
- the complex half is `unitaryPairFactorConjugationFor_complex` (module
  `UnitaryPairFactorConjugationComplex`), which uses no hypothesis.

The main theorem `unitaryPairFactorConjugation` applies this reduction to
`realUnitaryLanglandsParameterHermitian` at universe `0` (module
`Langlands.Representation.Archimedean.RealUnitaryHermitianParameterProof`), the Library's proof
of `RealUnitaryLanglandsParameterHermitianStatement`.
