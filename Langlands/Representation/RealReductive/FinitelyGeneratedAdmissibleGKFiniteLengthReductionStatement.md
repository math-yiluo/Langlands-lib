# Finite length from the Jacquet module: the reduction

`FinitelyGeneratedAdmissibleGKFiniteLengthReductionStatement` is the implication

```
MinimalParabolicPairExistenceStatement.{u, v} →
  CasselmanNilradicalQuotientStatement.{u, v, w} →
  OsborneFiniteGenerationStatement.{u, v, w} →
  JacquetModuleExactnessStatement.{u, v, w, w} →
  JacquetModuleFiniteLengthStatement.{u, v, w} →
  FinitelyGeneratedAdmissibleGKFiniteLengthStatement.{u, v, w}
```

It records Wallach's proof of Theorem 4.2.1 (*Real Reductive Groups I*, 1988, printed
p. 112), that a finitely generated admissible `(𝔤, K)`-module has finite length, as a
dependence on five results:

- `MinimalParabolicPairExistenceStatement`: every linear real reductive group has a minimal
  parabolic pair (Wallach §2.1.6, printed pp. 44–45);
- `CasselmanNilradicalQuotientStatement`: for a minimal pair and a nonzero finitely
  generated admissible module `X`, `X/𝔫X` is finite-dimensional and nonzero (Wallach
  Theorem 3.8.3, printed p. 98, used in this form in Theorem 4.1.5 (1), printed p. 111);
- `OsborneFiniteGenerationStatement`: for a minimal pair in inner type, a finitely generated
  admissible module is finitely generated over `U(𝔫_ℂ)` (Wallach Corollary 3.7.2, printed
  p. 96);
- `JacquetModuleExactnessStatement`: restriction from `j(Y)` to `j(X)` along an injective
  intertwiner into a module `Y` that is finitely generated over `U(𝔫_ℂ)` is surjective
  (Wallach Theorem 4.1.5 (2), printed p. 111, whose proof applies Osborne's corollary to `Y`);
- `JacquetModuleFiniteLengthStatement`: `j(X)` is a `𝔤_ℂ`-module satisfying both chain
  conditions (Wallach Lemma 4.1.4, printed pp. 110–111).

Here `j(X) = X^*[𝔫]` is `GKModule.jacquetModule` (module
`Langlands.Representation.RealReductive.JacquetModule`). The statements are applied with
all modules in the universe `w` of the target, which is why the exactness statement appears
with both module universes equal to `w`. The module
`FinitelyGeneratedAdmissibleGKFiniteLengthReductionProof` proves the implication.
