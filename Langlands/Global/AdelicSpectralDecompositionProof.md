# Langlands' spectral decomposition of `L²([G])`

`Langlands.Global.spectralDecomposition` proves
`Langlands.Global.SpectralDecompositionStatement` (Getz–Hahn Theorem 10.5.1), for
`[G] = A_G G(F) \ G(𝔸_F)` and the presented standard parabolics of the statement.
[Statement](AdelicSpectralDecompositionStatement.md)

The Lean proof is one application of `spectralDecomposition_of_reduction`
([reduction](AdelicSpectralDecompositionReduction.md)) to four theorems:

| Premise | Theorem | Source |
| --- | --- | --- |
| `RelativeWavePacketOrthogonalityStatement` | `relativeWavePacketOrthogonality` ([proof](AdelicRelativeWavePacketOrthogonalityProof.md)) | Lapid 2011, Proposition 2 and (4) |
| `RelativeWavePacketAssociationStatement` | `relativeWavePacketAssociation` ([proof](AdelicRelativeWavePacketAssociationProof.md)) | Arthur 2005, Theorem 7.2(a), (7.3) |
| `RelativeWavePacketCompletenessStatement` | `relativeWavePacketCompleteness` ([proof](AdelicRelativeWavePacketCompletenessProof.md)) | Delorme 2023, Theorem 7.9 |
| `GroupParabolicSpectrumStatement` | `groupParabolicSpectrum` ([proof](AdelicGroupParabolicSpectrumProof.md)) | Getz–Hahn (9.6), §10.5 |

How the reduction uses them:

- Item 2 of the statement is proved first. Its first part is `groupParabolicSpectrum`.
  For associate `P`, `P'` (a rational `w` and `c : M' → M` with
  `IsWeylConjugation p l p' l' w c`), the association theorem puts every generator of
  `L²_P([G])` in the closed subspace `L²_{P'}([G])`; applied to `w⁻¹` and `c⁻¹`
  (`isWeylConjugation_symm`) it gives the other inclusion. For non-associate `P`, `P'`, the
  orthogonality theorem gives `∫ Θ · conj Θ' = 0` for the generators, and
  `isOrtho_topologicalClosure_span` passes to the closed spans.
- Item 1: finiteness of the set `S` of the spaces is `standardParabolicSpectrumFiniteness`
  applied to the equality of the spaces of associate parabolics just proved. For density, an
  element of `L²([G])` orthogonal to `sSup S` is orthogonal to every square-integrable wave
  packet of every presented standard parabolic, hence zero by the completeness theorem.

## Provenance

Getz–Hahn, *An introduction to automorphic representations* (2024), registered as
`getz-hahn-2024-automorphic-representations`, §10.5, pp.281–282 (PDF pp.293–294): Theorem
10.5.1 with (10.21)–(10.24). Arthur, *An introduction to the trace formula* (2005),
registered as `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, Theorem 7.2 and (7.5),
printed p.35.

The four premises come from these sources:

- Orthogonality: Lapid 2011
  (`lapid-2011-asymptotic-inner-product-truncated-eisenstein`), Proposition 2 and (4),
  printed p.314. For non-associate parabolics the sum over Weyl maps in the inner-product
  formula is empty, so the pairing of the wave packets is zero.
- Association: Arthur 2005, Theorem 7.2(a) and the functional equation (7.3) of Eisenstein
  series.
- Completeness: Delorme 2023 (`delorme-2023-spectral-theorem-langlands`), Theorem 7.9, which
  states the density result as surjectivity of the synthesis map of its Theorem 6.1. The
  premise used here is the consequence of that result on the split-centre quotient `[G]`: a
  function orthogonal to every square-integrable wave packet vanishes almost everywhere.
- The whole-group space: Getz–Hahn (9.6), §9.1, the discrete spectrum of `L²([G])`.

The proof does not use the synthesis isometry of Lapid 2011, Theorem 2.
