# Equivalence of endoscopic data on the Weil domain

`Weil.DeltaZeroEquivalenceStatement` in `Langlands.Endoscopy.TransferFactor.WeilDatumEquivalence`
states the quasi-split factor comparison from the end of Langlands–Shelstad (1987), §4.4. It
uses [the Weil fixed-data predicate](WeilRelativeStatements.md): the map to absolute Galois
is continuous and dense, the complex dual groups are pinned, and the correspondence laws are
restricted to tori. The definitions of `deltaZero` and admissibility in [Relative](Relative.md)
are unchanged.

`D.IsEquivalence D' x` says that `x ∈ Ĝ` transports the subgroup `𝓗` to `𝓗'` and transports
`s` to `s'` modulo the center of `Ĝ`. The statement compares admissible choices for the same
pair `(γ_H, γ_G)` with strongly regular `γ_G`, first for `D` with `jH`, `s₀`, `sH`, then for
`D'` with all three maps conjugated by `x`. It concludes equality of the two products
`deltaZero`. In the factor comparison, the root terms do not use the dual identifications,
the §3.5 cocycle uses the two conjugated embeddings, and the two Tate–Nakayama terms see only
the restriction of the transported endoscopic element to the simply connected coroot
lattice. This is why the congruence modulo the center, not literal equality of `x s x⁻¹` and
`s'`, is the relevant equivalence condition.

The `D' = D` instance compares the dual-side identifications under `EndoscopicDatum.aut`.
It does not act on `γ_H` via an induced automorphism of `H`; `H`, its pinning data and the
cocharacter map `ℓ` are fixed. The section `s₀` is transported as well, so a comparison
holding `s₀` fixed is not part of this statement. The predicate on fixed data is required
only for `D`; for `D'` the quantified choices must satisfy `IsQuasiSplitChoice` for the
conjugated maps. The statement is for nonarchimedean `F`, with `𝓗` and `𝓗'` given as L-groups,
and does not supply admissible choices.
