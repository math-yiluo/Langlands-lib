# Localization at a stabilized compact compression

`Langlands.Jacquet.compressionStableImageLocalization` proves
`Langlands.Jacquet.CompressionStableImageLocalizationStatement`, the
localization clause of David Renard, *Représentations des groupes réductifs
p-adiques*, French edition dated 9 July 2026, VI.9.1, Proposition, printed
p. 197 / PDF p. 203. The proof follows the stable-power localization
argument of Appendix C.II, Proposition (printed p. 279 / PDF p. 285), for
the compressed action `C = compressedAction ρ hρ K hK g` on the fixed
vectors, with stable image `S` and power-kernel supremum `D`.

The exponent \(n = \max(b,1)\) is positive and at least the threshold
\(b\), so `CompactCompressionStationaryFrom.mono` moves the hypothesis to
\(n\). Its chain clause gives \(S = \operatorname{range}(C^n)\), and
`compactCompressionStablePower_of_stationaryFrom` gives the two stability
equalities \(\ker C^n = \ker C^{2n}\) and
\(\operatorname{range} C^n = \operatorname{range} C^{2n}\). With these,
`StabilityProof.iota_comp_subtype_injective` and
`StabilityProof.iota_comp_subtype_surjective` show that the restriction of
the canonical map `iota C` to \(S\) is bijective. The required equivalence
`e` is the inverse of this restriction, so `e.symm s = iota C s` for
\(s \in S\).

Intertwining: for `z` in the localization, the identity is checked after
applying the injective map `e.symm`. By `stableImageAction_apply` the
action on \(S\) is the restriction of `C`, and by `iota_intertwines`,
`iota C (C v) = localizedEnd C (iota C v)`; with `e.symm (e z) = z` both
sides become `localizedEnd C z`.

Projection: `ker_iota_eq_iSup` identifies the kernel of `iota C` with the
power-kernel supremum `D`. For a fixed vector `x`, the difference between
`x` and its projection onto \(S\) along \(D\) lies in \(D\)
(`Submodule.sub_projection_mem`, using the complement clause of the
hypothesis), so both have the same image under `iota C`. Applying `e`
gives `e (iota C x) = S.projectionOnto D h.2.symm x`.

Uniqueness: if another equivalence `e'` also satisfies the projection
equation, then `e'` and `e` agree on every element `iota C s` with
\(s \in S\). These elements exhaust the localization by surjectivity of
the restricted canonical map, so `e' = e`. The uniqueness argument uses
only the projection equation.
