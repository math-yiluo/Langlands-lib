# Two-block splits of a segment and their uniform refinement

## Setting

`F` is a nonarchimedean local field. For covers `σ r` of `GL_r(F)` with splitting data `D r`
and a faithful coefficient character `ε`, a segment `Θ = [a, b]_ρ` (`KPSegment`) has a base `ρ`
on the cover of `GL_{r₀}` (`Θ.rank = r₀ > 0`), a real step `Θ.exponent`, a start `a`
(`Θ.start`) and `k = b - a + 1` positions (`Θ.length`). Its member at the index `i`
(`KPSegment.member`) is `ρ ν ^ (Θ.exponent (a + i))`, and its degree is `deg Θ = k r₀`.

## Repositioned segments and the split shape

- `KPSegment.reposition a' l hl` is the segment with the base, rank and step of `Θ`, the start
  `a'` and `l > 0` positions.
- `KPSegment.reposition_start_member`: with the start of `Θ`, the member at `i` is the member
  of `Θ` at `i` (by definition).
- `KPSegment.reposition_shift_member`: with the start `a + l₁`, the member at `i` is the member
  of `Θ` at `l₁ + i`, since `Θ.exponent ((a + l₁) + i) = Θ.exponent (a + (l₁ + i))`.

For `l₁, l₂ > 0` with `l₁ + l₂ = k`:

- `KPSegment.split_degree_add`: `l₁ r₀ + l₂ r₀ = deg Θ`.
- `KPSegment.splitShape` is the two-block shape `(l₁ r₀, l₂ r₀)` of `deg Θ`
  (`BlockShape.ofPair`), and `KPSegment.splitShape_size_eq` gives its block sizes as
  `![l₁, l₂] j * r₀`.
- `KPSegment.splitRefinement` refines the two blocks into `l₁` and `l₂` blocks of size `r₀`
  (`uniformRefinement` of the module `SegmentSocleJacquetReduction`).
- `KPSegment.splitRefinement_flatten`: the flattened refinement is the uniform shape
  `Θ.shape = (r₀, …, r₀)`, by `eq_uniform_of_size_eq`, since every flattened block has size
  `r₀`.
- `KPSegment.splitShape_cuts_subset`: the cuts of the split shape are cuts of `Θ.shape`
  (`Aubert.cuts_subset_flatten`).
- `KPSegment.splitShape_roots_subset`: the root subset of `Θ.shape` is contained in that of the
  split shape (`kpUniformShape_roots_subset_of_dvd`, both block sizes being multiples of `r₀`).
- `KPSegment.splitRefinement_index_zero` and `KPSegment.splitRefinement_index_one`: the `j`-th
  block of the first, resp. second, block of the split has flattened index `j`, resp.
  `l₁ + j` (`finSigmaFinEquiv_apply`).

## The members along the refinement

From here on the covers are `G s = (K s).pointwiseMul (determinantTwist H c)` for central
2-cocycles `K s` with values in the `n`-th roots of unity, a pairing
`H : Fˣ →* Fˣ →* rootsOfUnity n F` and an integer `c`.

- `KPSegment.splitFineFamily` is the family over the flattened refinement whose `k`-th member
  is the member of `Θ` at the index `k`.
- `KPSegment.heq_splitFineFamily`: this family is heterogeneously equal to `Θ.factors`; the two
  index shapes are equal by `KPSegment.splitRefinement_flatten`.
- `KPSegment.heq_nested_splitFineFamily_zero` and `KPSegment.heq_nested_splitFineFamily_one`:
  read inside the first, resp. second, block of the split (`nestedRankRep`), the family has at
  `j` the member of `Θ` at `j`, resp. `l₁ + j`.

## The inner tensor hypothesis

Here `(n : F) ≠ 0` (`hn`) and every `n`-th root of unity `a` satisfies `a ^ n = 1` (`hA`).

`KPSegment.exists_tensor_of_heq` transports a full-word formula: suppose that for every
comparison `m` of the block Levi cocycle of `Θ'.shape` with `G (deg Θ')`, the normalized
Jacquet module `kpNormalizedJacquet` of a representation `Z'` along `Θ'.shape` is a metaplectic
tensor product (`IsGenuineMetaplecticTensorProduct`) of `Θ'.factors` for `m` and a character
`ω'`. Then for a degree `s = deg Θ'`, a shape `S'` heterogeneously equal to `Θ'.shape`, a
family `α'` whose member at `j` is heterogeneously equal to the member of `Θ'` at `j`, a
representation `π'` heterogeneously equal to `Z'` and any comparison `m'` for `S'`, the Jacquet
module of `π'` along `S'` is a metaplectic tensor product of `α'` for `m'` and some character of
the centre. The proof substitutes the equalities.

`KPSegment.exists_split_inner_tensor`: let `Θ₁ = Θ.reposition a l₁` and
`Θ₂ = Θ.reposition (a + l₁) l₂` be the two subsegments `[a, a + l₁ - 1]_ρ` and
`[a + l₁, b]_ρ`, and let `Z₁`, `Z₂` be representations of the covers of `GL_{l₁ r₀}` and
`GL_{l₂ r₀}` such that, for every comparison, the normalized Jacquet module of `Zᵢ` along
`Θᵢ.shape` is a metaplectic tensor product of `Θᵢ.factors` for a character `ωᵢ`. Then for
comparisons `mᵢ` of the two refined blocks, the normalized Jacquet module along the refinement
of the `i`-th block representation of the pair `(Z₁, Z₂)` (`blockPairFamily`) is a metaplectic
tensor product of the nested family of `KPSegment.splitFineFamily` for `mᵢ` and some character
of the centre. This is the inner tensor hypothesis of
`exists_refinedCoveredInduction_tensor_embedding`. The proof treats the two blocks with
`KPSegment.exists_tensor_of_heq`, using the index lemmas above and
`KPSegment.reposition_shift_member` for the second block.

## Origin

Internal combinatorics for the divisible-cut formula of Kaplan, Lapid and Zou,
Proposition 7.2 (doi:10.1090/ert/659): a cut of `[a, b]_ρ` after `l₁` positions gives the Levi
of `GL_{l₁ r₀} × GL_{l₂ r₀}`, whose blocks carry the segments `[a, a + l₁ - 1]_ρ` and
`[a + l₁, b]_ρ`, and whose refinement by blocks of size `r₀` is the uniform Levi of `[a, b]_ρ`.
