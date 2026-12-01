# The self-pair logarithmic limit for attached spectral systems

Module `Langlands.Global.Factors.CuspidalSelfPairLogLimitProof`. It proves
`Langlands.Global.CuspidalSelfPairLogLimitStatement` (module
`Langlands.Global.Factors.SpectralPairLogLimitStatement`) as `cuspidalSelfPairLogLimit`, from the
Library's logarithmic asymptotics of cuspidal pairs. Only the standard axioms are used.

## Results

- `SpectralPairLog.powerTrace_inv_scale`: if a spectrum `x` is multiplied by `c`, the power traces
  of its inverse are multiplied by `c^(-k)`.
- `SpectralPairLog.powerTrace_mul_inv_scale`: the product `tr(x^k) tr(x^(-k))` does not change
  when `x` is multiplied by a scalar.
- `cuspidalSelfPair_summable_tendsto F r T s hs`: for a cuspidal realization `T` and a spectral
  system `s` attached to its class there is a finite set `S₀` such that, for every finite `S`
  containing `S₀` and the exceptional set of `s`, the norms of the terms of the untwisted
  self-pair series `term s s 1` are summable for `Re σ > 1`, and `normalized s s 1 → 1` as
  real `σ → 1⁺`.
- `cuspidalSelfPairLogLimit`: the published statement, the second half of the previous result.

## The proof

1. From `HasSpectralSystem` take a realization `T'` in the class with a presentation `P` whose
   system is `s`.
2. `NormPowerTwist.exists_normPower_twist T'` gives `l` such that the twist `T₁` of `T'` by
   `|·|^(-l)` has unitary central character, is trivial on the split centre, and its conjugate
   realizes its contragredient, with the same two properties. Presentations `Q` of `T₁` and `Qd`
   of its conjugate with irreducible admissible components are built from
   `cuspidalIrreducibleAdmissibleFiniteSliceExistence`, `exists_presentation_of_finiteSlice` and
   `exists_small`.
3. `S₀` is the union of the exceptional sets of `Q` and `Qd` and of the finite set
   `finiteHeckeDeterminantTail` of the twist. For `v ∉ S`: the spectrum of `Q` at `v` is the
   spectrum of `P` multiplied by `|ϖ_v|^(-l)` (`spectralSystem_eigenvalues_eq` applied to
   `P.heckeDeterminantTwist` and `Q`), and the spectrum of `Qd` is the inverse of that of `Q`
   (`CuspidalOperatorRealization.eigenvalues_eq_map_inv_of_isContragredientOf`). With
   `powerTrace_mul_inv_scale` this shows that `term s s 1` at `(v, k)` is the logarithmic Euler
   term `logEulerTerm Qd Q` at `(v, k)`, for every complex `σ`.
4. Summability: `cuspidalPairAbsoluteConvergence` (Jacquet–Shalika I, Lemma (5.2) and
   Theorem (5.3)) for the pair `(conjugate of T₁, T₁)`.
5. The limit: `CuspidalPairLogAsymptoticsAt F` holds by
   `CuspidalPairLandauOrders.landauAsymptoticsReduction`, applied to
   `cuspidalPairAbsoluteConvergence` and to the partial continuation given by
   `CuspidalPairPartialContinuation.partialPairContinuationReduction` from the proved
   `CuspidalPairPoles.cuspidalPairPole`. Its self-pair case with `θ = 0`, for the pair
   `(conjugate of T₁, T₁)`, gives the limit `1` of the normalized series of `logEulerTerm Qd Q`,
   which is `normalized s s 1` by step 3.

## Sources

- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), 499–558, §5: Lemma (5.2) begins on printed
  p. 554 (PDF p. 56), Theorem (5.3) on printed p. 555 (PDF p. 57), and the self-pair logarithmic
  series and its convergence argument are on printed p. 556, equation (3) (PDF p. 58); §5 runs
  through printed p. 557. Used for the absolute convergence of step 4 (through
  `cuspidalPairAbsoluteConvergence`). Registered
  `provided-6d5abbbab517cf7269b6ab243e0d7a101940980b658f88cb722e13748f802ad4`.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic forms
  II*, Amer. J. Math. 103 (1981), 777–815, §4, (4.1), theorem on printed p. 805 (PDF p. 30), with
  the self-pair case on printed p. 806. Used for the limit of step 5. Registered
  `jacquet-shalika-1981-euler-ii`.
