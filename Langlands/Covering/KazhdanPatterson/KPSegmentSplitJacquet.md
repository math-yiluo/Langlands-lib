# The normalized Jacquet module of `Z(Θ)` at a two-block split

## A detection statement for socles

Setting: `σ` is a central 2-cocycle of `GL_r(F)` with values in the `n`-th roots of unity, for a
nonarchimedean local field `F`, with splitting data `D`, `(n : F) ≠ 0` and a faithful coefficient
character `ε`.

`refinedSocle_jacquet_nonempty_equiv` assumes:

- a block shape `B` of `r` with a refinement `S`, a block shape `B'`, and a root subset `I`
  whose root shape is both the flattened refinement `B.flatten S` (`hC₀`) and `B'` (`hB'`),
  with `I` contained in the root subset of `B` (`hIK`);
- an irreducible genuine representation `T` of the covered Levi of `B`, a smooth representation
  `X` of the covered Levi of `B.flatten S`, and an injective morphism `f₀` from `T` to the
  normalized relative induction of `X` (`refinedCoveredInductionFunctor`);
- a genuine representation `τ` of the covered Levi of `B'` and an isomorphism `eX` between the
  pullbacks of `X` and `τ` to the covered standard Levi of `I` (along `kpShapeLeviEquiv`);
- a genuine representation `Z` of the cover that is a strong irreducible socle
  (`IsIrreducibleSocle`) of the normalized induction `kpNormalizedInduction` of `τ`, and whose
  normalized Jacquet module `kpNormalizedJacquet` along `B` is irreducible (`hR`).

It concludes that the normalized Jacquet module of `Z` along `B` is equivalent to `T`.

Proof. Let `K'` be the root subset of `B`, and `T'`, `τ'` the pullbacks of `T` and `τ` to the
covered standard Levis of `K'` and `I`. Composing `f₀` with `refinedCoveredInductionKPLeviIso`
and `eX` gives an injective morphism from `T'` to the induction `kpLeviInduction` of `τ'` from
`I` to `K'`. Induction from `K'` to the whole group is exact
(`kpLeviInduction_mapsShortExactIntertwiners`), and by induction in stages
(`kpLeviParabolicStages`) the induction of `T'` to the whole group embeds in the induction `P` of
`τ'` to the whole group. The induction of `T'` has finite length
(`kpLeviInduction_univ_hasFiniteLength`). The pullback of `Z` along `kpWholeLeviEquiv` is a
strong socle of `P` (via `kpNormalizedInductionShapeIso`), so it embeds in the induction of `T'`
(`IsIrreducibleSocle.finiteLengthSubobjectEmbedding`), by a nonzero map since `Z` is nonzero. The
Jacquet module of `Z` along `K'` is irreducible (`kpNormalizedJacquetShapeIso` and `hR`), so by
`kpLeviJacquetEquivOfNonzero` it is equivalent to `T'`, and pulling back along `kpShapeLeviEquiv`
(`equivOfCompMulEquiv`) gives the claim.

## The segment setting

`F` is a nonarchimedean local field, `n` a positive integer (`[NeZero n]`), `(n : F) ≠ 0` (`hn`)
and every `n`-th root of unity `a` satisfies `a ^ n = 1` (`hA`). The covers are
`G s = (K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`, for central 2-cocycles `K s` with
values in the `n`-th roots of unity, a pairing `H : Fˣ →* Fˣ →* rootsOfUnity n F` and an integer
`c`, with splitting data `D s` and a faithful coefficient character `ε`.

`exists_tensor_transport_of_heq`: for equal block shapes `C = C'` of `r`, a root subset `I` with
root shape `C` (and `C'`), comparisons `m₀` for `C` and `m'` for `C'`, heterogeneously equal
families `α` and `α'`, and a metaplectic tensor product `X` of `α` for `m₀` and `ω`, there is a
metaplectic tensor product `X'` of `α'` for `m'` and `ω` whose pullback to the covered standard
Levi of `I` is isomorphic to that of `X`. Proof: substitute `C' = C` and `α' = α`, take
`X' = X` and change the comparison (`isGenuineMetaplecticTensorProduct_iff_of_comparison`).

## The divisible-cut formula

`KPSegment.split_jacquet_tensor` concerns a segment `Θ = [a, b]_ρ` (`KPSegment`) with base `ρ`
on the cover of `GL_{r₀}` and `k = b - a + 1` positions, and `l₁, l₂ > 0` with `l₁ + l₂ = k`. The
subsegments are `Θ.reposition a₁ l₁` and `Θ.reposition a₂ l₂` (module
`KPSegmentTwoBlockRefinement`), with `a₁ = a` (`ha₁`) and `a₂ = a + l₁` (`ha₂`), that is,
`[a, a + l₁ - 1]_ρ` and `[a + l₁, b]_ρ`. It assumes:

- `hcmp`: every block shape of every positive degree `s` admits a comparison
  (`NormalizedTwoCocycle.MapData`) of its block Levi cocycle with `G s` whose cochain is `1`;
- `hskew`: the pairing is skew, `H b a = (H a b)⁻¹`, and `hrad`: its radical
  `{a | ∀ b, H a b = 1}` is the subgroup of `n`-th powers;
- `htorus`: the torus law `G s (diag t, diag v) = torusPairing H c t v` for every `s`;
- the base `ρ` is irreducible (`hbase`) and quasicuspidal (`IsKPQuasicuspidal`, `hquasi`),
  `s₀` is its reducibility exponent (`IsKPReducibilityExponent`, `hexpo`), and the step of `Θ`
  is `s₀` or `-s₀` (`hsign`);
- `Z` is a `Z(Θ)_ω`, `Z₁` a `Z([a, a + l₁ - 1]_ρ)_{ω₁}` and `Z₂` a `Z([a + l₁, b]_ρ)_{ω₂}`
  (`IsKPSegmentSocle`), for characters `ω`, `ω₁`, `ω₂` of the centres of the covers.

It concludes that for every comparison `m` of the block Levi cocycle of the split shape
`Θ.splitShape = (l₁ r₀, l₂ r₀)` with `G (deg Θ)`, the normalized Jacquet module of `Z` along the
split shape is a metaplectic tensor product (`IsGenuineMetaplecticTensorProduct`) of the pair
`(Z₁, Z₂)` (`blockPairFamily`) for `m` and `ω`.

## Proof of `KPSegment.split_jacquet_tensor`

1. `hcmp` supplies comparisons with cochain `1` for the split shape, for the flattened
   refinement and for the two refined blocks.
2. `Z₁` and `Z₂` are irreducible (strong socles). By `KPSegment.split_compatible` (module
   `KPSegmentSplitCompatibility`), `ω` is compatible with the block tensor of `(Z₁, Z₂)`, so
   `exists_isGenuineMetaplecticTensorProduct` gives a metaplectic tensor product `T` of
   `(Z₁, Z₂)` for `ω` and the comparison of the split shape.
3. `KPSegment.socle_fullWord` (module `KPSegmentSocleFullWord`) gives the full-word formulas of
   `Z₁` and `Z₂` for every comparison, and `KPSegment.exists_split_inner_tensor` turns them into
   the inner tensor hypothesis on the refinement of the split. Then
   `exists_refinedCoveredInduction_tensor_embedding` gives a metaplectic tensor product `X` of
   the members of `Θ` on the flattened refinement (`KPSegment.splitFineFamily`), for `ω`, with an
   injective morphism from `T` to the normalized relative induction of `X`.
4. By `IsKPSegmentSocle`, `Z` is a strong socle of the normalized induction of a metaplectic
   tensor product `τ` of `Θ.factors` for some comparison and `ω`. `exists_tensor_transport_of_heq`
   moves `X` to the uniform shape `Θ.shape` (equal to the flattened refinement by
   `KPSegment.splitRefinement_flatten`, the families being heterogeneously equal by
   `KPSegment.heq_splitFineFamily`), and two metaplectic tensor products of the same irreducible
   members with the same central character are isomorphic
   (`nonempty_iso_of_isGenuineMetaplecticTensorProduct`, which uses the torus law, `hskew` and
   `hrad`). This gives the isomorphism of pullbacks between `X` and `τ` on the uniform covered
   standard Levi.
5. The Jacquet module of `Z` along the split shape is irreducible, by
   `kpNormalizedJacquet_isIrreducible_at_coarsening`: the cuts of the split are cuts of the
   uniform shape (`KPSegment.splitShape_cuts_subset`), `τ` is quasicuspidal
   (`kpMetaplecticTensor_quasicuspidal` with `IsKPQuasicuspidal.realPowerTwist`), `Z` is a
   subrepresentation of the induction of `τ`, and the uniform Jacquet module of `Z` is
   irreducible by `KPSegment.socle_fullWord`.
6. `refinedSocle_jacquet_nonempty_equiv` (with `KPSegment.splitShape_roots_subset`) gives an
   equivalence between the Jacquet module of `Z` along the split shape and `T`. Hence the Jacquet
   module is a metaplectic tensor product of `(Z₁, Z₂)` for the comparison of step 1
   (`IsGenuineMetaplecticTensorProduct.of_iso`), and for every comparison `m`
   (`isGenuineMetaplecticTensorProduct_iff_of_comparison`).

## Origin

For a step `s₀` this is the divisible-cut formula for `Z(Δ)_ω` of Kaplan, Lapid and Zou,
Proposition 7.2 (doi:10.1090/ert/659): `r_{(q r₀, (k - q) r₀)}(Z(Δ)_ω)` is the metaplectic
tensor product `(Z([a, a + q - 1]_ρ)_{ω₁} ⊗ Z([a + q, b]_ρ)_{ω₂})_ω`, with tensor products as in
§4.2 there. For a step `-s₀` the members are those of a segment of step `s₀` in decreasing order,
and the theorem gives the divisible-cut formula for `L(Δ)_ω` through the reversed segment
(module `KPSegmentReverse`). The detection statement and the route through the relative
induction of a refined tensor are the implemented proof; the hypotheses on the pairing, the
torus law and the comparisons hold for the covers built from the Hilbert norm residue pairing in
either convention (module `KPFiniteBlockComparisons`).
