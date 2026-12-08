# A normalizing function for a block parabolic subgroup

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.ParabolicNormalizer`.

- `isClosed_unipotentRadical`, `parabolic_locallyCompact`, `unipotentRadical_locallyCompact`:
  topological facts on `P_A` and its radical; `decompositionHomeomorph_symm_val`: the inverse of
  the Library's `BlockShape.decompositionHomeomorph` is `(u, m) ↦ u ι_A(m)`.
- `exists_parabolic_normalizer`: for a σ-finite Haar measure `μT` on `Fˣ` and an additive Haar
  measure `μ` on `F`, there is a continuous `ζ ≥ 0` on `GL_N(F)` with
  `∫_M ∫_x ζ(u_A(x) ι_A(m) g) dx dm = 1` for every `g`, for the product of the measures
  `borelHaar μT μ` of the blocks on `M` and the product measure `μ^{dim}` on the radical
  coordinates.

In the coordinates `p = u m` of `P_A = U_A M_A`, right translation by `u₀ m₀` acts by
`(u, m) ↦ (u · m u₀ m⁻¹, m m₀)`, so the product of the radical entry measure (right invariant,
`radicalCoordinateMeasure_isMulRightInvariant`) and of the Levi measure (right invariant) is a
right invariant measure on `P_A`, finite on compacts and positive on open sets as the image of a
product of Haar measures under a homeomorphism. The Library's
`QuotientIntegration.exists_continuous_isNormalizingFunction` gives `ζ`, and
`SourceRadicalStandard.map_radicalEntryMeasure_val` rewrites the radical integral in the scalar
coordinates.
