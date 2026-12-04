# Weak precedence of covered segments in degree one

The module `Langlands.Covering.KazhdanPatterson.OrderOneSegmentPrecedence`
proves `Langlands.KazhdanPatterson.orderOneWeaklyPrecedes_iff`. Fix the covers
`(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)` by the trivial group
`rootsOfUnity 1 F`. For two cuspidal segments `Δ Γ : KPCuspidalSegment`,

    Δ.WeaklyPrecedes Γ ↔
      (orderOneCuspidalLinear Δ).Precedes (orderOneCuspidalLinear Γ).

The left side is the covered relation of `KPSegmentRelations`: some cuspidal
segment weakly equivalent to `Δ` precedes `Γ`. Covered precedence asks that the
two segments be linked (neither set of members contains the other, and their
union is the set of members of a cuspidal segment), and that they have
presentations `[a₁, b₁]` and `[a₂, b₂]` on one cuspidal line with `a₁ < a₂`,
`b₁ < b₂` and `a₂ ≤ b₁ + 1`. The right side is `Segment.Precedes` for the
ordinary segments over the same local field: the segments are linked and the
beginning of the second is the `|det| ^ k` twist of the beginning of the first
for some natural number `k > 0`.

## Declarations

- `orderOneCuspidalBase Δ`: the ordinary supercuspidal transport of the base of
  `Δ` (`orderOneBaseTransport`).
- `orderOneCuspidalFirst Δ`: the ordinary beginning of `Δ`, the `|det| ^ a` twist
  of `orderOneCuspidalBase Δ`, where `a` is the start of `Δ`
  (`orderOneSegmentFirst`).
- `orderOneCuspidalLinear Δ`: the ordinary segment with beginning the class of
  `orderOneCuspidalFirst Δ` and the length of `Δ` (`orderOneLinearSegment`).
- `orderOneWeaklyPrecedes_iff`: the theorem.

The following private declarations carry the proof.

- `coverClassAt r`, `coverClass`: a ranked ordinary supercuspidal class
  `ρ` goes to the pair of its rank and the isomorphism class of the genuine
  representation `orderOneFromLinear` of a representative, the pullback along
  the projection of the cover. These pairs are the classes in which
  `KPSegment.support` records the members of a covered segment.
- `coverClassAt_injective`, `coverClass_injective`: the map is injective.
- `memberClass`, `coverClass_member`: `coverClass` sends the member at index
  `i` of `orderOneCuspidalLinear Δ` to the ranked class of the member at index
  `i` of `Δ`.
- `coverClass_support`: `coverClass` maps the support of
  `orderOneCuspidalLinear Δ` onto the support of `Δ`.
- `support_eq_iff_linear`, `support_subset_iff_linear`: equality and
  containment of supports of cuspidal segments are equality and containment of
  the supports of their ordinary segments.
- `baseDatum Δ`: the ordinary cuspidal datum of `orderOneCuspidalBase Δ`.
- `linearCoordinates`: `orderOneCuspidalLinear Δ` has integral coordinates
  `a` and `a + l - 1` on the line through `baseDatum Δ`, where `a` is the start
  and `l` the length of `Δ`.
- `interval_base`: the ordinary segment of `Δ.interval a l` begins at the
  `|det| ^ a` twist of `baseDatum Δ`.
- `segment_eq_of_base_length`: ordinary segments with the same beginning and
  length are equal.
- `twisted`, `twistedRankedClass_eq`: genuine representations that are
  isomorphic after identifying their ranks have real power twists with the same
  ranked class.
- `support_eq_of_weakEquivalence`: weakly equivalent cuspidal segments have the
  same support.
- `weakEquivalence_refl`: every cuspidal segment is weakly equivalent to itself.
- `linear_precedes_of_covered_precedes`,
  `covered_precedes_of_linear_precedes`: the two directions of the comparison
  for covered precedence.

## Proofs

**Ranked classes.** `coverClassAt r` is the map of isomorphism classes induced
by the functor `orderOneFromLinear`. If the images of two ordinary
supercuspidal objects are isomorphic, applying `orderOneToLinear` and the
round trip `orderOneLinearRoundTrip` on both sides gives an isomorphism of the
ordinary objects. `SupercuspidalRep.isoMk` lifts it to the full subcategory of
supercuspidal representations, so `coverClassAt r` is injective. Equal pairs
`coverClass ρ = coverClass ρ'` have equal ranks, and then equal classes by the
injectivity at that rank.

**Supports.** By `segmentFactor_isRepresentedBy` the member at index `i` of
`orderOneCuspidalLinear Δ` is the class of the ordinary factor
`segmentFactor` at `i`. The exponent of `Δ` is `1` by `orderOneSegment_exponent`,
so `orderOneSegmentFactorIso` identifies this factor with the transport of the
covered member at `i`. Pulling back along the projection and composing with
`orderOneGenuineRoundTrip` gives `coverClass_member`. Comparing the two ranges
index by index gives `coverClass_support`. Since `coverClass` is injective,
`Set.image_eq_image` and `Set.image_subset_image_iff` turn equality and
containment of the covered supports into the same relations for the ordinary
supports.

**Weak equivalence.** `IsWeaklyEquivalent Δ Δ'` gives cuspidal segments `δ`
and `δ'` of equal rank with the supports of `Δ` and `Δ'`, the same start and
length, and weakly equivalent bases. In degree one,
`isKPWeaklyEquivalent_one_iff` makes the bases isomorphic. The member at index
`i` is the real power twist of the base by `s (a + i)`, where `s` is the
exponent and `a` the start, and both exponents are `1`. Hence the members at
each index have the same ranked class (`twistedRankedClass_eq`), and the two
supports are equal.

**Forward direction.** From `Δ.WeaklyPrecedes Γ` take `Δ'` weakly equivalent to
`Δ` with `Δ'.Precedes Γ`. The supports of `Δ` and `Δ'` agree, so the supports
of their ordinary segments agree. Integral twists of supercuspidal classes act
freely (`AllFieldBZ.Classification.cuspidalIntegralTwistFreeness`), so
`Segment.eq_of_support_eq` makes the two ordinary segments equal. It remains
to derive ordinary precedence from `Δ'.Precedes Γ`. Noncontainment transports
by `support_subset_iff_linear`. The union witness `Ξ` gives the ordinary union
witness `orderOneCuspidalLinear Ξ`, whose support has the right image under the
injective `coverClass`. The presentations in `Δ'.Precedes Γ` are a cuspidal
segment `δ` with the support of `Δ'` and the interval `δ.interval a₂ l` with
the support of `Γ`. By `Segment.eq_of_support_eq` again, their ordinary
segments are those of `Δ'` and `Γ`. With `a₁` the start of `δ`, the ordinary
beginning of `Γ` is the `|det| ^ a₂` twist of `baseDatum δ`, which is the
`|det| ^ k` twist of the ordinary beginning of `Δ'` for `k = a₂ - a₁ > 0`
(`CuspidalDatum.twist_twist`).

**Converse.** Suppose the ordinary segments of `Δ` and `Γ` are linked with union
`Ξ`, and the beginning of the second is the `|det| ^ k` twist of the beginning
of the first, with `k > 0`. Put `ρ = baseDatum Δ`, `a` the start of `Δ` and
`b = a + k`. The beginning of the ordinary segment of `Γ` is the `|det| ^ b`
twist of `ρ`. Hence the interval `Γ' = Δ.interval b (length of Γ)` has the same
ordinary segment as `Γ` (`segment_eq_of_base_length`), and by
`support_eq_iff_linear` the same support as `Γ`. The beginning of `Ξ` lies in
the union of the two supports, so by `HasIntegralCoordinates.mem_support_iff`
it is the `|det| ^ s` twist of `ρ` for an integer `s`. The interval
`Δ.interval s (length of Ξ)` has ordinary segment `Ξ` and is the covered union
witness. The presentations are `Δ` itself and `Γ'`, and `a < b` because
`k > 0`. If the end of `Δ` were at least the end of `Γ'`, then
`HasIntegralCoordinates.support_subset_iff` would put the support of `Γ` inside
that of `Δ`, contrary to linkedness. If `b` exceeded `t = a + (length of Δ)`,
the integer `t` would lie between the exponents `a` and `b` of two members of
`Ξ`, so the `|det| ^ t` twist of `ρ` would lie in the support of `Ξ`, which is
the union of the two supports. By
`HasIntegralCoordinates.twist_mem_support_iff` it lies in neither support.
Hence `b ≤ a + (length of Δ)`, the last condition of covered precedence. This
proves `Δ.Precedes Γ`, and `Δ.WeaklyPrecedes Γ` follows with
`weakEquivalence_refl`.

## Sources

The covered relations follow Kaplan, Lapid and Zou, *Classification of
irreducible representations of metaplectic covers of the general linear group
over a non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087:
weak equivalence of representations, Definition 4.2 (p. 1063, PDF p. 23); weak
equivalence of segments, Definition 7.3 (p. 1082, PDF p. 42); linkage,
precedence and weak precedence of segments (p. 1083, PDF p. 43). The retained
PDF is `kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`.
[DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)

Ordinary linkage and precedence are defined in Zelevinsky, *Induced
representations of reductive p-adic groups II. On irreducible representations
of GL(n)*, Ann. Sci. Éc. Norm. Supér. (4) 13 (1980), 165–210, §4.1 (p. 184,
PDF p. 21). The retained PDF is `zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[DOI 10.24033/asens.1379](https://doi.org/10.24033/asens.1379)
