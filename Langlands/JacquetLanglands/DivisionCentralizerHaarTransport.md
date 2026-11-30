# Haar measures and scalars on corresponding regular centralizers

The module `Langlands.JacquetLanglands.DivisionCentralizerHaarTransport` collects the facts about
the centralizers of corresponding elements `g ∈ GL_n(F)` and `x ∈ Dˣ` (`Corresponds F D g x`)
used to compare orbital integrals over central quotients. Here `F` is a nonarchimedean local
field and `D` a finite-dimensional central division algebra over `F` with its module topology,
which makes `D` a topological ring; `GL_n(F)` and `Dˣ` carry their Borel σ-algebras.

## Associated Haar measures

`Corresponds.map_centralizerEquiv_of_associated` (for `F` of characteristic zero): if `μ` on
`glCentralizer g` and `ν` on `divisionCentralizer x` are associated Haar measures
(`IsDivisionAssociatedMeasure`, module `Langlands.JacquetLanglands.DivisionMatching`), then the
canonical isomorphism `Corresponds.centralizerEquiv` (module
`Langlands.JacquetLanglands.MatchingCentralizers`) carries `μ` to `ν`.

Both centralizers have a largest compact open subgroup
(`regularCentralizer_hasLargestCompactOpenSubgroup`, module
`Langlands.BaseChange.RegularCentralizerCompact`;
`divisionCentralizer_hasLargestCompactOpenSubgroup`, module
`Langlands.JacquetLanglands.RegularDivisionCentralizer`). Every isomorphism of topological groups
between them carries the Haar measure normalized on that subgroup to the normalized one on the
other side (`HasLargestCompactOpenSubgroup.map_haar`, module
`Langlands.BaseChange.CompactCentralizerNormalization`). Writing `μ` as a multiple of the
normalized measure, the canonical isomorphism and the isomorphism witnessing the association send
`μ` to the same measure, which is `ν`. The proof of `divisionRegularTransfer` (module
`Langlands.JacquetLanglands.DivisionRegularTransfer`) uses the same normalization.

## Scalars in the centralizers

`center_le_centralizer`: the centre of a group lies in the centralizer of each element.

`splitCentralizerScalars g hn` and `divisionCentralizerScalars x` identify `Fˣ` with the centre
viewed as a subgroup of the centralizer, by composing `splitScalarCenter` and
`divisionScalarCenter` (module `Langlands.JacquetLanglands.ScalarCenters`) with the
identification of `Z.subgroupOf C` with `Z` for `Z ≤ C`.

`Corresponds.centralizerEquiv_apply_splitCentralizerScalars`: the canonical isomorphism of the
centralizers sends the scalar `a` on the split side to the scalar `a` on the division side. It
comes from an `F`-algebra isomorphism, so this is `Corresponds.centralizerEquiv_apply_scalar`.
One Haar measure on `Fˣ` therefore induces matching Haar measures on the scalar subgroups of the
two centralizers.

## Compact central quotients in the division group

`compactSpace_divisionSubgroup_centerQuotient`: for a closed subgroup `H` of `Dˣ` containing the
centre `Z`, the quotient `(Z ∩ H) \ H` is compact.

`exists_isCompact_zpow_smul_mem` (module
`Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof`) gives a
nonzero element `p` of `F` and a compact set `C ⊆ D`, not containing `0`, such that every nonzero
element of `D` has a multiple by an integer power of `p` in `C`. The units with value in `C` form a
compact set, and its intersection with `H` is compact. For `h ∈ H`, the corresponding power of
`p` is a central unit `z ∈ H` with `z h` in that compact set, so `h = z⁻¹ (z h)`. A compact set
of representatives modulo `Z ∩ H` gives a compact quotient
(`Langlands.Induction.compactSpace_leftQuotient_of_compact_representatives`, module
`Langlands.Group.LeftQuotientInversion`).
