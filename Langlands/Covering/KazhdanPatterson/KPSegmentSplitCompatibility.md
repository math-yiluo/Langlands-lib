# Compatibility of the central character of `Z(Θ)` with a two-block split

## Setting

`F` is a nonarchimedean local field, `n` is a positive integer (`[NeZero n]` where stated),
`(n : F) ≠ 0` (`hn`) and every `n`-th root of unity `a` satisfies `a ^ n = 1` (`hA`). The covers
are `G s = (K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`, for central 2-cocycles
`K s` with values in the `n`-th roots of unity, a pairing `H : Fˣ →* Fˣ →* rootsOfUnity n F`
and an integer `c`, with splitting data `D s` and a faithful coefficient character `ε`.
`Θ = [a, b]_ρ` is a segment (`KPSegment`) of these covers with base `ρ` on the cover of
`GL_{r₀}`; `Θ.reposition a l₁` and `Θ.reposition (a + l₁) l₂` are the subsegments
`[a, a + l₁ - 1]_ρ` and `[a + l₁, b]_ρ` for `l₁ + l₂ = b - a + 1`, and `Θ.splitShape` is the
two-block shape `(l₁ r₀, l₂ r₀)` (module `KPSegmentTwoBlockRefinement`).

Several statements use the following standing hypotheses on the pairing and the covers:

- `hskew`: the pairing is skew, `H b a = (H a b)⁻¹`;
- `hrad`: its radical `{a | ∀ b, H a b = 1}` is the subgroup of `n`-th powers;
- the torus law: `G s (diag t, diag v) = torusPairing H c t v` (`hσ` for the degree in
  question, `htorus` for every `s`).

## Results

- `KPSegment.socle_character_inl`: if the base `ρ` is irreducible and `Z` is a `Z(Δ)_ω`
  (`IsKPSegmentSocle`), then for a comparison `m` of the block Levi cocycle of the uniform shape
  with identity cochain (`hm : ∀ g, m.cochain g = 1`), under `hskew`, `hrad` and the torus law
  for `G (deg Δ)`, the character `ω` is genuine: `ω (inl a) = ε a` for every `n`-th root of unity
  `a`. Proof: `Z` is a strong socle of the induction of a metaplectic tensor product of
  `Δ.factors` for some comparison `m'`; the tensor property is transported to `m`
  (`isGenuineMetaplecticTensorProduct_iff_of_comparison`), which gives the compatibility of `ω`
  with the block tensor (`centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct`), and
  the first half of `kpBlockTensor_compatible_iff_blockScalar` is the claim. The members are
  irreducible by `KPSegment.member_isIrreducible`.
- `blockPairFamily_isIrreducible`: the two-block family `blockPairFamily x y` of two
  irreducible representations consists of irreducible representations.
- `KPSegment.prod_kpBlockScalar_split`: for `a : Fˣ`, the product over the members of `Θ` of
  the block scalars `kpBlockScalar` equals the product of the corresponding products for the
  two subsegments. Here the block scalar of a member is, by definition, its value
  `kpScalarPowerValue` at `a`: for a nonzero member on which the lift of `a ^ n I` acts by a
  scalar, that scalar. Proof: the three products are products over `Fin k`, `Fin l₁` and
  `Fin l₂` of the values on the members of `Θ` at `i`, `i` and `l₁ + i`
  (`KPSegment.reposition_shift_member`), and `Finset.prod_range_add` splits the first.
- `KPSegment.split_compatible`: assume `hcmp` (every block shape of every positive degree `s`
  admits a comparison of its block Levi cocycle with `G s` with identity cochain), `hskew`,
  `hrad`, `htorus`, an irreducible base, a comparison `mB` for the split shape with identity
  cochain, a `Z(Θ)_ω`, a `Z([a, a + l₁ - 1]_ρ)_{ω₁}` called `Z₁` and a
  `Z([a + l₁, b]_ρ)_{ω₂}` called `Z₂` (each `IsKPSegmentSocle`). Then `ω` is compatible
  (`CentralCharacterCompatible`) with the block power tensor `coveredLeviBlockPowerTensor` of
  `(Z₁, Z₂)` on the covered Levi of the split shape: the ambient centre acts through `ω` on that
  tensor wherever it meets the determinant-power subgroup.

## Proof of `KPSegment.split_compatible`

By `kpBlockTensor_compatible_iff_blockScalar` for the split shape and `mB` (the block
representations `Z₁`, `Z₂` are irreducible, being strong socles), compatibility means that `ω` is
genuine and that for every `a : Fˣ` the value of `ω` at the lift of `a ^ n I` is the product of
the block scalars of `Z₁` and `Z₂`. Genuineness is `KPSegment.socle_character_inl` for `Θ`, with
the comparison supplied by `hcmp` for the uniform shape. For the second part, the product of the
two block scalars is `kpScalarPowerValue Z₁ a * kpScalarPowerValue Z₂ a`; by
`KPSegment.kpScalarPowerValue_of_socle` each is the product of the block scalars of the members
of the subsegment, by `KPSegment.prod_kpBlockScalar_split` their product is the product over the
members of `Θ`, and by `KPSegment.character_eq_prod_kpBlockScalar` this is the value of `ω` at
the lift of `a ^ n I`.

## Origin

This is the compatibility of the central characters needed to form the metaplectic tensor
product `(Z(Δ₁)_{ω₁} ⊗ Z(Δ₂)_{ω₂})_ω` in the divisible-cut formula of Kaplan, Lapid and Zou,
Proposition 7.2 (doi:10.1090/ert/659); tensor products of blocks with a compatible central
character are those of §4.2 there. The hypotheses on the pairing, the torus law and the
comparisons with identity cochain hold for the covers built from the Hilbert norm residue
pairing in either convention: the module `KPFiniteBlockComparisons` proves
`kpHilbertPairing_skew`, `kpHilbertPairing_radical`, `kpHilbertFamily_diag` and
`kpHilbertFamilyBlockMapData`, whose cochain is `1` by definition.
