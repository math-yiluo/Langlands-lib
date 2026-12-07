# L² approximation of translated symmetric wave packets

`Langlands.Global.wavePacketTranslation` proves `WavePacketTranslationStatement`
(module `Langlands.Global.AdelicSpectralTransformInputs`) without hypotheses.

For a connected reductive group over a number field, the statement keeps the
supplied presented parabolics, the common maximal Iwasawa compact, the Haar
measures, spectral coordinates, weights and Weyl parameter maps. For a supplied
family of imaginary intertwining operators, a smooth compact family in its
symmetric space, admissible Eisenstein continuations, a point `y` of `G(𝔸)` and
`ε > 0`, it gives a smooth compact family in the same symmetric space and new
admissible continuations whose packet sum, with reciprocal Weyl-set weights, lies
within `ε` in `L²` of the right translate by `y` on the full Haar quotient
`G(F) \ G(𝔸)`.

## Proof

The proof applies `wavePacketTranslationContinuationReduction` to four inputs.

1. `leviRestrictionCenterTransfer`, at universe `0`, supplies the normalized
   Levi restriction center transfer.
2. `intertwiningConstantTermDifference` supplies the translation polynomials
   for the Eisenstein constant-term difference.
3. `intertwiningInvertedRootTubeReduction` supplies continuation of the tested
   intertwining terms with poles along the inverted roots. Its two inputs are
   the inverted-root expansion, obtained by
   `intertwiningInvertedRootExpansion_of_inputs` from
   `intertwiningMeromorphicContinuation` and `intertwiningCocycle`, and
   `intertwiningInvertedRootIntegrability`.
4. For the local estimate, `localWavePacketInnerProduct_of_standardInputs`
   gives `LocalWavePacketInnerProductStatement` from three proved results and
   three hypotheses that the reduction supplies: pointwise continuation, joint
   root control and square-integrable expansions. The three results are:
   - the uniform form of Lapid's Proposition 1 together with Arthur's
     orthogonal projection property of truncation,
     `LocalTruncatedEisensteinFamilyUniformInnerProductStatement`, obtained by
     `localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics` from
     `localTruncatedEisensteinFamilyUniformAsymptotics`;
   - the limit of the integrated main terms, `wavePacketMainTermLimit`;
   - standardization of the truncated packets,
     `truncatedWavePacketStandardization`.

   The reduction's local-estimate input accepts either the norm bound or the
   inner product formula; the proof supplies the inner product formula.

The proof does not use `SpectralTransformStatement`, whose conclusion includes
the range invariance of the spectral transform, or any theorem that concludes
it. The import closure of this module does not contain
`Langlands.Global.AdelicSpectralTransformReduction`, where
`spectralTransformReduction` derives `SpectralTransformStatement` from five
inputs, one of them `WavePacketTranslationStatement`. Through
`wavePacketTranslationContinuationReduction` the proof does use another of
those inputs, `EisensteinImaginaryContinuationStatement`, which
`eisensteinImaginaryContinuationBridge` proves from the meromorphic
continuation of Eisenstein series, their holomorphy on the imaginary axis and
their absolute convergence.

## Sources

- J. Arthur, *An introduction to the trace formula* (2005), §7, printed
  pp. 32–35, for the induced right action, covariance and symmetry.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein
  series* (2024), §§8.3–8.6, for continuation and root control.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series* (2011), §2, pp. 311–312 (conventions), §3, Proposition 1,
  p. 313, and Proposition 2, p. 314, and §8, pp. 328–330 (proof of
  Proposition 2 and Lemma 10, bound (19)), for the packet inner product, the
  main-term limit and the norm bound.
