# Proof of the entire continuation of the Jacquet integral of `GL_r(ℂ)`

Lean module: `Langlands.Covering.KazhdanPatterson.KPComplexJacquetEntireContinuationProof`.
Namespace: `Langlands.KazhdanPatterson`.

`kpComplexJacquetEntireContinuation` proves `KPComplexJacquetEntireContinuationStatement` (module
`KPComplexJacquetEntireContinuationStatement`): for every `r`, every `k ∈ ℤ^r` and every flat
family `F` of the principal series of `GL_r(ℂ)` for `k` (`IsKPComplexFlatFamily k F`), there is an
entire function `c` on `ℂ^r` with `c s = kpComplexCoordinateJacquetIntegral (F s)` for every `s` in
`kpComplexDominantRegion r`.

## Implemented proof

The proof is one application:

`kpComplexJacquetEntireContinuation_of_seminormBound kpComplexJacquetContinuationSeminormBound`.

* `kpComplexJacquetContinuationSeminormBound` (module `KPComplexJacquetContinuationSeminormBound`)
  proves `KPComplexJacquetContinuationSeminormBoundStatement`: for every compact set `C` of
  parameters there are finitely many words `D` of skew-Hermitian matrices and a constant `M` such
  that every entire continuation `c` of the Jacquet integral of a `U(r)`-finite flat family `F`
  satisfies `|c s| ≤ M · B` on `C` whenever `|R(D) F_0| ≤ B` on `U(r)` for all these words.
* `kpComplexJacquetEntireContinuation_of_seminormBound` (module
  `KPComplexJacquetEntireContinuationReduction`) derives the statement from that bound. For
  `r = 0` the parameter space is a point and the Jacquet integral itself is entire. For `r + 1` it
  approximates the common restriction `Φ` of the `F s` to `U(r+1)` by the left convolutions
  `w_t * Φ` with normalized polynomial peaks `w_t` on `U(r+1)` (module
  `KPComplexJacquetProfileApproximation`). These are compact-finite profiles, so their standard
  sections are `U(r+1)`-finite flat families whose Jacquet integrals have entire continuations
  `c_t`. The seminorm bound makes `(c_t)` uniformly Cauchy on compact sets; the limit `c` is
  entire, since a locally uniform limit of holomorphic functions on an open subset of `ℂ^n` is
  holomorphic (proved in that module by induction on `n` with Hartogs' theorem). At a dominant `s`
  the absolute convergence of the Jacquet integral and the uniform convergence `w_t * Φ → Φ` give
  `c s = kpComplexCoordinateJacquetIntegral (F s)`.

The Markdown of `KPComplexJacquetEntireContinuationReduction` gives the reduction step by step.

## Sources

The statement's Markdown cites Kazhdan and Patterson, *Metaplectic forms* (§I.6), and H. Jacquet,
*Archimedean Rankin–Selberg integrals* (2009, §3.3 and §7.2), who cites N. Wallach, *Real
Reductive Groups II*, Theorem 15.4.1. Passing from `U(r)`-finite vectors to smooth vectors by a
uniform bound in finitely many seminorms is the usual continuity argument for such continuations;
the Lean proof follows that pattern, with the bound and the approximation proved in the modules
named above.
