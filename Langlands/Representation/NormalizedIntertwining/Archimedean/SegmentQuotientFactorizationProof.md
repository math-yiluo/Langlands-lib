# The archimedean segment square

This module proves

```lean
theorem segmentQuotientFactorization : SegmentQuotientFactorizationStatement
```

the factorization square through the normalized segment image of Mœglin–Waldspurger (1989),
§I.11 (i), p. 641, over `ℝ` and `ℂ`. The statement is in
`Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramInputs`: for every
realization `E(t)` of `I(J, t)` and every family `N_σ` presented through `E`, at each point
where `A₂ = N(w, w'π', w'λ'(t))`, `A₄ = N(σw, w'π', w'λ'(t))` and `N_σ` are holomorphic,
`E(t) h = A₂(t) f` implies `N_σ(t) h = A₄(t) f`, as functions on `GL_N(F)`.

## Proof

The proof composes three results of the Library.

* `segmentQuotientFactorizationStatement_of_restrictedCocycleStatement`, in
  `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientFactorizationReduction`,
  derives the square from `RestrictedCocycleStatement`, the cocycle relation of MW §I.1 (1)
  for the normalized operators restricted to the regular locus. Its Markdown page describes
  the argument: the cleared cocycle identity gives the square on a dense open set of
  parameters, and continuity in `t`, read in the compact picture, extends it to every point
  where `A₂`, `A₄` and `N_σ` are holomorphic.
* `restrictedCocycle_of_normalizedCocycle`, in
  `Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycleReduction`,
  derives `RestrictedCocycleStatement` from `NormalizedCocycleStatement`, the full normalized
  cocycle relation of MW §I.1 (1) over `ℝ` and `ℂ`; it is applied to
  `normalizedCocycle : NormalizedCocycleStatement`, in
  `Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedCocycleProof`.

The proof does not use `SegmentDiagramStatement`, nor any result that depends on it.
