# Proof of `CompactCentreTraceTransferStatement`

`Langlands.RealReductive.compactCentreTraceTransfer` proves
`CompactCentreTraceTransferStatement` (module
`Langlands.Representation.RealReductive.CompactCentreTraceTransfer`) for a linear real
reductive group `R` of inner type, with `R₀ = R.zeroReductive hR` the real reductive group on
`⁰G` and `χ` a character of `A_G = R.splitComponent` such that `a ↦ (χ a : ℂ)` is continuous.
It is the Library's restriction theorem from `G` to `⁰G`. All four clauses (o), (a), (b) and
(c) are derived from the product decomposition `G = ⁰G × A_G` with `A_G` central. That
decomposition is part (i) of `SplitComponentProductStatement`, proved in the Library as
`splitComponentProduct`; in the literature it is Wallach 1988, 2.2.2, printed p. 48, and
Borel–Wallach 2000, 0.3.2, printed p. 5. The sources of the inverse-character convention are
listed at the end of this page.

The theorem assembles results of five modules, all in the namespace
`Langlands.RealReductive.RealReductiveGroup`.

- (o) `R₀` is of inner type (`zeroReductive_isInnerType`) with trivial split component
  (`zeroReductive_splitComponent`), both in
  `Langlands.Representation.RealReductive.ZeroReductiveInnerType`; `R₀.zeroGroup = ⊤`
  (`zeroGroup_zeroReductive`, in
  `Langlands.Representation.RealReductive.ZeroReductiveProjection`); and the centre of `⁰G` is
  compact (`isCompact_center_zeroGroup`, in
  `Langlands.Representation.RealReductive.ZeroGroupCentre`).
- (a) A Hilbert representation `σ` of `⁰G` is equivalent to the restriction of
  `extendRepresentation hR χ hχ σ`, which has `A_G`-character `χ⁻¹`
  (`extendRepresentation_action_splitComponent`,
  `isEquivalent_restrict_extendRepresentation`); and `isEquivalent_iff_restrict` compares
  equivalence before and after restriction. These are in
  `Langlands.Representation.RealReductive.ZeroGroupRestriction`.
- (b) `isIrreducible_iff_restrict`, `isAdmissible_iff_restrict` and `isUnitary_iff_restrict`,
  also in `Langlands.Representation.RealReductive.ZeroGroupRestriction`; the hypothesis
  `Nontrivial π.Space` of clause (b) is passed to `isUnitary_iff_restrict` as an instance.
- (c) `restrict_mem_testFunction`, `existsUnique_restrict_eq` and `hasTraceOn_restrict_iff`, in
  `Langlands.Representation.RealReductive.ZeroGroupTestFunction`. For the trace equivalence the
  proof substitutes `μ = μ₀.map Subtype.val`, for the Borel measurable structures on
  `R.zeroGroup` and on `R₀.zeroGroup` (`MeasurableSpace` with `BorelSpace`) that the statement
  quantifies over.

`hasTraceOn_restrict_iff` holds, for these Borel structures and the pushforward measure, for
every Hilbert representation of `G` and every function on `G`. The hypotheses of clause (c)
that `π` has `A_G`-character `χ⁻¹` and that `f` lies in `TestFunction R χ` are not used for the
trace equivalence.

## Sources

- Wallach 1988, 2.2.2, printed p. 48, proves that `S × ⁰G⁺ → G⁺`, `(s, g) ↦ s g`, is an
  isomorphism of Lie groups. Borel–Wallach 2000, 0.3.2, printed p. 5, states that a group of
  connected type is the direct product of its split component and `⁰G`. The Library's
  `splitComponentProduct` gives this decomposition for groups of inner type.
- Clozel–Delorme 1985, last remark, printed p. 387, concerns a real reductive group with
  non-compact centre `C` and representations square integrable modulo `C`. It fixes the
  central character `χ` on all of `C` and asks the test function to transform under `C` by
  `χ⁻¹`. This is the inverse-character pairing used by the statement, up to replacing `χ` by
  `χ⁻¹`; the statement imposes covariance only under `A_G`. The remark says nothing about the
  subgroup `⁰G`, its inner type or its centre.
- Kottwitz 1992, §4, (4.1), printed p. 660, is a trace formula for the adelic group of a
  division algebra with involution, where `G/A_G` is anisotropic over `ℚ`. There the test
  function transforms under `A_G(ℝ)⁰` by a character and the representations have the inverse
  character on `A_G(ℝ)⁰`. That is the convention of `TestFunction R χ` with the
  `A_G`-character `χ⁻¹`.

The page of `CompactCentreTraceTransferStatement` compares the two centres in detail.
