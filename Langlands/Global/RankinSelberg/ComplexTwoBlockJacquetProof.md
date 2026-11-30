# The local two-block archimedean Jacquet integral over `ℂ`

Module `Langlands.Global.RankinSelberg.ComplexTwoBlockJacquetProof`. It proves the statement
`Langlands.Global.ArchimedeanTwoBlockJacquetComplexStatement` of
[CuspidalPairEisensteinArchimedeanLocalJacquetStatement](../Factors/CuspidalPairEisensteinArchimedeanLocalJacquetStatement.md)
as `Langlands.Global.archimedeanTwoBlockJacquetComplex`.

## Auxiliary results (namespace `Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockJacquetProof`)

- `columnsEquiv r t`: a `(t+1) × (r+1)` matrix and its columns. `exists_openCellHaar_eq`: the image
  of `openCellHaar ℂ r t` under `columnsEquiv` is `c · columnMeasure μ r t` for some `c > 0`
  (uniqueness of Haar measure, `Measure.isAddLeftInvariant_eq_smul`, with
  `Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure`).
- `columnsMeasurableEquiv`, `openCellHaar_transfer`: if `X ↦ G(columnsMatrix X)` is integrable for
  `columnMeasure μ r t`, then `G` is integrable for `openCellHaar ℂ r t` and
  `∫ G d(openCellHaar) = c · ∫ G(columnsMatrix X) dX`.
- `jacquetIntegrand_columnsMatrix`: the integrand `jacquetIntegrand ℂ r t ψ_a f s` of the statement,
  at `columnsMatrix X`, is `ComplexTwoBlockContinuation.integrand`; the superdiagonal sum of `u'(Y)`
  is `Y_(t,0)` and `conj ψ_a = ψ_(-a)`.
- `differentiable_twistExponent_right`: `s ↦ twistExponent q₁ q₂ s` is holomorphic.
- `characterList_get` (namespace `Langlands.Global`): a list `d` of `n` complex characters is
  `characterList l q` with `l_i`, `q_i` the weight and exponent of its `i`-th entry
  (`Langlands.Archimedean.characterOfParams_eta`).

## The proof

Given `r`, `t`, `d₁`, `d₂`, `a` and `s₀`, write `d_k = characterList l_k q_k` and fix the Haar
measure `complexStandardMeasure` of `ℂ`.

1. By `complexJacquetNonzero` for `GL_N` there is a compact-finite standard vector `f₀` of exponent
   `twistExponent q₁ q₂ s₀` and weights `join l₁ l₂` with nonzero continued Jacquet value at the
   identity for the parameter `-a`. Its compact restriction `φ` is a compact profile, and
   `W_N[φ](twistExponent q₁ q₂ s₀)(1) ≠ 0` (`canonicalJacquetFamily_eq_continuedJacquet`,
   `standardSection_compactRestriction`).
2. The section is `f = inducedSection μ a hφ q₁ q₂`; `ComplexTwoBlockSection.isInducedSection` gives
   `IsInducedSection` for the product span of the exact models of `d₁` and `d₂`.
3. Put `c(s) = c · W_N[φ](twistExponent q₁ q₂ s)(1)`. It is entire (holomorphy of the canonical
   family in the exponents), hence meromorphic on `ℂ` and analytic at `s₀`, and `c(s₀) ≠ 0`.
4. `ComplexTwoBlockContinuation.continuation` gives `σ` such that for `Re s > σ` the integrand is
   integrable over the columns with integral `W_N[φ](twistExponent q₁ q₂ s)(1)`;
   `openCellHaar_transfer` and `jacquetIntegrand_columnsMatrix` turn this into integrability of the
   Jacquet integrand for `openCellHaar ℂ r t` with integral `c(s)`.

## Provenance

This is the local archimedean part of the proof of Theorem 5.1 of Shahidi, *On certain
L-functions*, Amer. J. Math. 103 (1981), pp. 351–352 (PDF pp. 56–57): the local archimedean
integral converges absolutely for `Re s` large, coincides there with the Whittaker functional
`λ(-2sρ₀, π_v, θ, χ_v)`, whose analytic continuation is given by Proposition 3.2 (p. 333, PDF p. 38:
the Whittaker functional of the induced representation is the principal-series Whittaker
functional, entire in the inducing parameter), and a local vector can be chosen with nonzero value
at the identity. Over `ℂ` the standard modules of the blocks are principal series
(Jacquet, *Archimedean Rankin–Selberg integrals*, 2009, §2), which is why the canonical
principal-series Jacquet families of the Library serve as the Whittaker functionals of the blocks.
The present proof is formalized directly: the comparison is proved on the chambers by Fubini over
`N_N` (`ComplexTwoBlockChamberIdentity`) and continued along a complex line of internal exponents
(`ComplexTwoBlockContinuation`).
