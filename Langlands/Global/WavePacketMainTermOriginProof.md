# Proof of the value at the origin of the `(G, M)`-family of Lapid's main terms

Module `Langlands.Global.WavePacketMainTermOriginProof` proves

`Langlands.Global.wavePacketMainTermOrigin : WavePacketMainTermOriginStatement`

([statement](LocalWavePacketMainTermOriginStatement.md)) with no hypotheses. The statement is
the second clause of `WavePacketMainTermFamilyStatement`. Take the hypotheses of that statement,
a representative `t₀` of the identity of `Ω(P, P)`, a representative `w` of an element of
`Ω(P, P')` with inverse `t'` on parameters, and an imaginary parameter `λ = i x` in the common
domains of holomorphy. Then the inner product on `P` of the expansions of `φ(λ)` and
`M(t', wλ)φ'(wλ)` in `A^2_P` equals the inner product on `P'` of the expansion of `M(w, λ)φ(λ)`
with `φ'(wλ)`. In words, `(φ(λ), M(w⁻¹, wλ)φ'(wλ))_P = (M(w, λ)φ(λ), φ'(wλ))_{P'}` on the
imaginary axis.

## Proof

The proof is the single term

```lean
wavePacketMainTermOriginReduction MainTermFamily.intertwiningSquareIntegrableExpansion
```

which applies two Library theorems:

- `wavePacketMainTermOriginReduction` (module
  `Langlands.Global.LocalWavePacketMainTermOriginReduction`,
  [page](LocalWavePacketMainTermOriginReduction.md)) proves
  `WavePacketMainTermOriginReductionStatement`, which is the implication
  `IntertwiningSquareIntegrableExpansionStatement → WavePacketMainTermOriginStatement`.
  That module derives the adjointness identity from the finite meromorphic expansion of
  `M(w, λ)φ` in square-integrable forms and from the continued adjunction of the intertwining
  operators (`intertwiningContinuedAdjunction_of_inputs` applied to
  `intertwiningConvergentAdjunction` and `intertwiningReflectedRegionAgreement`).
- `MainTermFamily.intertwiningSquareIntegrableExpansion` (module
  `Langlands.Global.LocalWavePacketMainTermFamilyProof`,
  [page](LocalWavePacketMainTermFamilyProof.md)) proves
  `IntertwiningSquareIntegrableExpansionStatement` with no hypotheses. It applies
  `intertwiningSquareIntegrableExpansionReduction` to
  `intertwiningRegularSquareIntegrable_of_automorphy intertwiningUniformAutomorphy`, to the
  meromorphic continuation `MainTermFamily.intertwiningMeromorphicContinuation₀` and to the
  unitarity on the imaginary axis `MainTermFamily.intertwiningImaginaryUnitarity`.

`WavePacketMainTermOriginStatement` has no universe parameters, and the reduction concludes it
exactly, so the term has the type of the target without any universe annotation. The module
`Langlands.Global.LocalWavePacketMainTermFamilyProof` uses the same application, with the binders
of the family statement supplied, for the second conjunct of `wavePacketMainTermFamily`. The
checked axioms of `wavePacketMainTermOrigin` are `propext`, `Classical.choice` and `Quot.sound`.

## Sources

The mathematics is that of the two theorems applied; their pages give the detailed references.

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, §8, p.328: the value at `Λ = 0`
  of the coefficients of the `(G, M)`-families of the main terms, identified "by adjointness and
  change of variable".
- J. Arthur, *On a family of distributions obtained from Eisenstein series II: Explicit
  formulas*, Amer. J. Math. 104 (1982), registered as `arthur-1982-eisenstein-distributions-II`,
  §§1–2: the intertwining operators, their functional equations and the `(G, M)`-families.
