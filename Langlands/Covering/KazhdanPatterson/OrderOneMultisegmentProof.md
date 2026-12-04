# Comparing multisegment representations in degree one

The module `Langlands.Covering.KazhdanPatterson.OrderOneMultisegmentProof`
proves
`Langlands.KazhdanPatterson.orderOneMultisegment : OrderOneMultisegmentStatement.{u}`.
Fix the covers `G s = (K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)` by
the trivial group `rootsOfUnity 1 F`, and an enumeration
`d : KPMultisegmentOrdering … r` of cuspidal segments whose degrees sum to `r`.
For each position `i`, the ordinary segment begins at the transport
`orderOneCuspidalFirst (d.segments i)` of the first member of `d.segments i` and
has the same length. With these ordinary segments:

- the covered order condition `d.IsPrecedenceOrdered` (no earlier segment
  weakly precedes a later one) is the ordinary condition that no earlier
  segment precedes a later one;
- for every character `ω` of the centre of the rank-`r` cover and every genuine
  `X` on which the centre acts by `ω`, `d.IsZelevinskySocle ω X` holds exactly
  when the transport `X₀` of `X` is the irreducible socle of the ordinary
  product of some ordinary segment socles, with the ordinary order condition
  (`SegmentProductDatum.IsZelevinskySocle`);
- likewise `d.IsLanglandsHead ω X` holds exactly when `X₀` is the irreducible
  head (`IsIrreducibleHead`) of the ordinary product of some ordinary segment
  heads, with the ordinary order condition.

## Declarations

Segment blocks, for a segment presentation `Δ₀ : KPSegment` with irreducible
quasicuspidal base (`hi`, `hq`) and step `1` (`he`):

- `orderOneSegmentBlock_character`: if `X` is a covered segment socle or head
  for `ω`, then `X` is irreducible and the centre acts on it by `ω`.
- `orderOneSegmentSocle_transport`, `orderOneSegmentHead_transport`: a covered
  segment socle (head) for `ω` is irreducible and its transport is an ordinary
  segment socle (head) of `orderOneLinearSegment Δ₀ hi hq`.
- `orderOneSegmentSocle_lift`, `orderOneSegmentHead_lift`: the pullback
  `orderOneFromLinear` of an ordinary segment socle (head) of
  `orderOneLinearSegment Δ₀ hi hq` is a covered segment socle (head) for some
  central character.
- `orderOneCuspidalFirst_iso`: `orderOneCuspidalFirst Δ` is isomorphic to the
  transport of the first member of a cuspidal segment `Δ`.
- `orderOneCuspidalSocle_transport`, `orderOneCuspidalHead_transport`,
  `orderOneCuspidalSocle_lift`, `orderOneCuspidalHead_lift`: the four block
  statements for a cuspidal segment, whose step is `1` by
  `orderOneSegment_exponent`.

Products, for an enumeration `d`:

- `orderOneMultisegmentLinear d i`: the ordinary segment
  `orderOneCuspidalLinear (d.segments i)`.
- `OrderOneMultisegmentBlocks d`: families of ordinary smooth representations
  of `GL` of the degrees of these segments.
- `orderOneMultisegmentDatum d blocks`: the ordinary `SegmentProductDatum` with
  these segments and blocks.
- `orderOneMultisegmentTransport d π`, `orderOneMultisegmentLift d A`: the
  ordinary transports of covered blocks `π`, and the covered pullbacks of
  ordinary blocks `A`.
- `orderOneMultisegment_order_iff`: the covered order condition is the ordinary
  order condition of the segments `orderOneMultisegmentLinear d`.
- `orderOneMultisegment_induced_iso`: for irreducible covered blocks `π` and a
  metaplectic tensor product `τ` of them, the transport of the normalized
  induction of `τ` is isomorphic to the ordinary product of the transported
  blocks.
- `orderOneMultisegment_realize`: for irreducible ordinary blocks `A`, some
  metaplectic tensor product of their pullbacks, for some central character
  `χ`, has normalized induction whose transport is isomorphic to the ordinary
  product of `A`.
- `orderOneMultisegment_socle`, `orderOneMultisegment_head`: the two relations
  in positive length.
- `orderOneMultisegment_zero`: the two relations for the empty enumeration.
- `orderOneMultisegment_relations`: the two relations for every enumeration.
- `orderOneMultisegmentComparison`: `OrderOneMultisegmentComparison` for every
  enumeration, with ordinary beginnings `orderOneCuspidalFirst`.
- `orderOneMultisegment`: the theorem.

The private lemma `isIrreducibleSocle_self'` states that an irreducible
representation is its own irreducible socle, witnessed by the identity.

## Proofs

**Segment blocks.** `kpNormalizedInduction_hasCentralCharacter` shows that the
centre acts by `ω` on the normalized induction of a metaplectic tensor product
for `ω`. The injective map of a socle or the surjective map onto a head carries
this to `X` (`HasScalarCharacter.of_injective`, `of_surjective`), which gives
`orderOneSegmentBlock_character`. With the central character in hand, the
transport statements are the forward directions of
`orderOneSegment_constituents`. For the lifts, `exists_orderOneMetaplecticTensor`
supplies a map of extensions `m₀`, a metaplectic tensor product `τ₀` of the
members and its central character `χ₀`. `segmentInducedIsoOfRepresented`
moves the ordinary relation from the given representative of the beginning to
`orderOneSegmentFirst`, `orderOneSegment_compare` transfers it to the induction
of `τ₀`, and `orderOneLinearRoundTrip` identifies the target with the transport
of the pullback.

**Order condition.** Both order conditions say that no pair `i < j` is related,
by weak precedence of covered segments on one side and by ordinary precedence
on the other. `orderOneWeaklyPrecedes_iff` identifies the two relations for
each pair.

**Products.** `orderOneMultisegment_induced_iso` is
`orderOneInduction_iso_product` for the shape of `d`. In
`orderOneMultisegment_realize` the pullbacks of the irreducible blocks are
irreducible by `orderOneToLinear_isIrreducible_iff` and the round trip, and
`exists_orderOneMetaplecticTensor` supplies `m`, `τ` and `χ`. The normalized
product functor applied to the round-trip isomorphisms
`orderOneLinearRoundTrip` replaces the transported blocks by `A`.

**Positive length.** `IsZelevinskySocle` asks for the covered order condition
and an irreducible socle `X` of a representation `Q` that is isomorphic to the
normalized induction of a metaplectic tensor product `τ` for `ω` of covered
segment socles `π i`. In the forward direction the ordinary blocks are the
transports of the `π i`. They are ordinary segment socles by
`orderOneCuspidalSocle_transport`, and `orderOneConstituents_iff` carries the
socle relation along the transport of `Q ≅ induction of τ` followed by
`orderOneMultisegment_induced_iso`. The order condition is
`orderOneMultisegment_order_iff`. In the reverse direction the ordinary
blocks `A i` are segment socles, hence irreducible.
`orderOneMultisegment_realize` gives `m`, `τ` and `χ`, and
`orderOneConstituents_iff` makes `X` the irreducible socle of the induction of
`τ`. Since the centre acts on the nonzero constituent `X` by `ω`,
`orderOneMetaplecticTensor_of_constituent` shows that `τ` is a metaplectic
tensor product for `ω`. The blocks of `τ` are covered segment socles for some
central character by `orderOneCuspidalSocle_lift`, and `Q` is the induction of
`τ` itself. The head relation is proved in the same way with heads, the
explicit order condition and `IsIrreducibleHead`.

**Empty enumeration.** If `d` has length `0`, then `r = 0` and `GL_0(F)` is
trivial (`GeneralLinear.subsingleton_of_rank_eq_zero`). The covered relations
for the empty enumeration ask for a line `Q` on which the centre acts by `ω`
with `X` as irreducible socle or head. The ordinary relations ask that `X₀`
be the irreducible socle or head of the empty ordinary product, and the
ordinary order condition holds trivially. If `X` satisfies a covered relation
it is irreducible, so `X₀` is irreducible by
`orderOneToLinear_isIrreducible_iff`, hence of dimension one by
`SegmentProductRankZero.finrank_one_of_irreducible`. The empty product is a line
by `SegmentProductRankZero.zeroDatumLineEquiv`, and a linear isomorphism of two
lines is an isomorphism of representations of the trivial group. So the empty
product is isomorphic to `X₀`, and `X₀` is its irreducible socle and head
(`isIrreducibleSocle_self'`, `isIrreducibleHead_self`). Conversely, if `X₀`
satisfies an ordinary relation it is irreducible, so `X` is irreducible and of
dimension one, and `Q = X` itself is the line required, with `X` as its own
irreducible socle and head.

**The theorem.** `orderOneMultisegment_relations` combines the empty case and
the positive-length case. `orderOneMultisegmentComparison` supplies the
beginnings `orderOneCuspidalFirst` with `orderOneCuspidalFirst_iso`, the order
equivalence `orderOneMultisegment_order_iff`, and, for each `ω` and `X`, the
four implications of `orderOneMultisegment_relations`, matching the existential
witness of each implication separately against the local definitions in the
statement. `orderOneMultisegment` applies it to every enumeration.

## Sources

The covered classification relations follow Kaplan, Lapid and Zou,
*Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, Represent. Theory 27
(2023), 1041–1087: weak precedence (p. 1083, PDF p. 43) and Theorem 7.5
(p. 1084, PDF p. 44). The retained PDF is
`kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`.
[DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)

The ordinary relations follow Zelevinsky, *Induced representations of
reductive p-adic groups II. On irreducible representations of GL(n)*, Ann. Sci.
Éc. Norm. Supér. (4) 13 (1980), 165–210: the unit representation of `GL_0`
(§1.7, p. 173, PDF p. 10), precedence (§4.1, p. 184, PDF p. 21), the ordered
socle classification (Theorem 6.1, p. 188, PDF p. 25), and the segment heads
(§9.1, p. 197, PDF p. 34). The retained PDF is `zelevinsky-1980-induced-ii`,
SHA-256 `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[DOI 10.24033/asens.1379](https://doi.org/10.24033/asens.1379)
