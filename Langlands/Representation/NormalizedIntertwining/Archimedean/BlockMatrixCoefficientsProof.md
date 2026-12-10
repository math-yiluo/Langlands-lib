# Proof of `BlockMatrixCoefficientStatement`

Module: `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficientsProof`.

This module proves

```
theorem blockMatrixCoefficients : BlockMatrixCoefficientStatement
```

the statement of the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficients`: for
`F = ℝ` and `F = ℂ`, every irreducible admissible block `b` of `GL_n(F)` with a `K`-invariant
positive form `h` skew under `𝔤𝔩_n(F)` has, for each `K`-finite `u`, a finitely supported family
`θ` representing `h(u, ·)` as an integral over finitely many `K`-orbits, and the values
`Λ_{θ_u}(R(x) v)` satisfy the unitarity relation (ii) and the Cauchy–Schwarz bound (iii) for
every `x ∈ GL_n(F)`. The page of that module states the conditions in full.

## Proof

The theorem is one application of the implication

```
blockMatrixCoefficientReduction :
  UnitaryGlobalizationStatement.{0, 0, 0} → AnalyticMatrixCoefficientStatement.{0, 0, 0, 0}
    → BlockMatrixCoefficientStatement
```

(module `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficientReductionProof`)
to two general theorems on linear real reductive groups, each taken in universe `0`:

1. `Langlands.RealReductive.unitaryGlobalization : UnitaryGlobalizationStatement`
   (module `Langlands.Representation.RealReductive.UnitaryGlobalizationProof`), Harish-Chandra's
   unitary globalization theorem: an admissible `(𝔤_ℂ, K)`-module with a positive definite
   `K`-invariant Hermitian form skew under `𝔤` is the Harish-Chandra module of a unitary
   representation, unique up to a unitary isomorphism compatible with the embeddings.
2. `Langlands.RealReductive.analyticMatrixCoefficient : AnalyticMatrixCoefficientStatement`
   (module `Langlands.Representation.RealReductive.AnalyticMatrixCoefficientProof`): the
   matrix coefficients of `K`-finite, `Z(𝔤_ℂ)`-finite smooth vectors are real analytic, and two
   such coefficients that agree on `K` and are compatible with a `(𝔤, K)`-intertwining map agree
   on all of `G`.

The universe parameters match those of the hypotheses of the reduction, since
`Langlands.GeneralLinear n F` and the spaces of `K`-finite functions of the blocks live in
`Type`.

The page of `BlockMatrixCoefficientReductionProof` describes how the reduction uses the two
theorems. Part (i) needs only admissibility. The existence half of unitary globalization gives
a unitary representation `H` of `GL_n(F)` and an isometric `(𝔤, K)`-isomorphism `e` from
`(b.KFinite, h)` onto its Harish-Chandra space. Part (b) of the determination of coefficients,
applied with the right regular representation on `C(GL_n(F), ℂ)` as second representation,
gives `Λ_{θ_u}(R(x) v) = ⟨e u, H(x) e v⟩` for every `x`. Then (ii) is the unitarity of `H`
and (iii) the Cauchy–Schwarz inequality.

## Sources

The mathematics is that of the two general theorems and of the reduction, and their pages give
the sources followed, among them N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988,
3.4.9, Theorem 3.4.11 (printed pp. 85–86), Lemma 6.A.4.1 and Theorem 6.A.4.2 (printed
pp. 220–224), and Harish-Chandra, *Representations of a semisimple Lie group on a Banach
space I*, Trans. Amer. Math. Soc. 75 (1953).
