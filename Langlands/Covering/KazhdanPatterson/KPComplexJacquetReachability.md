# Polynomial weights in the Jacquet integral as right derivatives

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`), on `GL_{n+1}(ℂ)`.

## Reachable families

- `wordSum l s G = ∑_{(w, c) ∈ l} c(s) · jac (nPic (R(w) G))` for a list `l` of words `w` of
  matrices with coefficients `c`, where `R(w) = iteratedRightDerivative ℂ w`.
- `Reachable k f`, for a family `s ↦ f s` of polynomial functions on the coordinates, says: there
  are a weight `W`, a depth `L` and a list `l` of words with entire coefficients such that every
  `f s` has weight at most `W`, and for every `s` with `IsDeep L s` and every `G` in the principal
  series of `kpComplexCharacterFamily k s`,
  `jac (f s · nPic G) = wordSum l s G`.

`wordSum_append`, `wordSum_smul` and `wordSum_append_word` compute `wordSum` on concatenations,
coefficient multiples, and words extended on the right (`R(w ++ [X]) G = R(w) (R(X) G)`).
`integrable_of_wS` restates `integrable_mul_nPic`.

## Closure

- `Reachable.zero`, `Reachable.one` (the empty word with coefficient `1`), `Reachable.add` (the
  lists are concatenated; `jac` is additive on the integrable functions involved),
  `Reachable.smul` (multiplication by an entire coefficient), `Reachable.congr`.
- `Reachable.step`: if `f` is reachable and `constMat X` is `IsWMat δ`, then
  `s ↦ qMul k s X · f s - D(f s)[vField X]` is reachable, with the words of `f` extended by `X` on
  the right. For `G` in the principal series, `jac_mul_nPic_rightDerivative` applied to `G`
  rewrites the integral of `(qMul k s X · f s - D(f s)[vField X]) · nPic G` as the integral of
  `f s · nPic (R(X) G)`. Since `R(X) G` again lies in the principal series, the reachability
  identity of `f` at `R(X) G` turns this into the word sum of `f` evaluated at `R(X) G`, which is
  the word sum with `X` appended on the right of each word (`wordSum_append_word`). The weight
  bound comes from `qMul_mem` and `fieldDeriv_mem_weightSpace`.
