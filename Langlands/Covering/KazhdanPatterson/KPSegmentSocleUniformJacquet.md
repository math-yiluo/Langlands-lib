# The uniform Jacquet module of a segment socle, given adjacent reducibility

The setting is the family of covers `G s = (K s) ⊗ determinantTwist H c` of
`GL_s(F)`, over a nonarchimedean local field `F`, with coefficients `μ_n(F)`,
`n` nonzero in `F`, and open local splittings. Let `Δ` be a segment of these
covers whose step `Δ.exponent` is positive and whose base is irreducible and
quasicuspidal (`IsKPQuasicuspidal`). Let `τ` be a metaplectic tensor of the
segment family `Δ.factors` for some comparison `m` and central character `ω`,
and let `Z` be a strong socle (`IsIrreducibleSocle`) of its normalized
induction `kpNormalizedInduction` to `G (deg Δ)`.

`KPSegment.socle_uniformJacquet_nonempty_equiv` proves that the normalized
Jacquet module of `Z` along the uniform shape of `Δ` (`kpNormalizedJacquet`) is
equivalent to `τ`. It assumes a hypothesis this file does not prove: for every
adjacent pair `k, k + 1`, the relative induction of the pulled-back tensor from
the uniform root-subset Levi to the Levi merging the pair is reducible.

The pullback of `τ` to the root-subset Levi is irreducible and, as a tensor of
quasicuspidal factors, cuspidal (`kpMetaplecticTensor_quasicuspidal`,
`isKPStandardCuspidal_of_shape`). `KPSegment.exists_blockScalarStandard` and
`exists_word_separation_of_blockScalars` supply the separating central elements
required by `kpUniformSocle_jacquet_nonempty_equiv`. The strong socle and the
Jacquet module are transported between the block-shape and root-subset
functors by `kpNormalizedInductionShapeIso`, `kpNormalizedJacquetShapeIso` and
`kpWholeLeviEquiv`. This is the full-word clause for `Z(Δ)` in Kaplan, Lapid and
Zou, Proposition 7.2, conditional on the adjacent reducibility input. That
input is their two-cuspidal reducibility (Proposition 6.10, §§6.4 and 7.1),
transferred to the adjacent merged Levi.
