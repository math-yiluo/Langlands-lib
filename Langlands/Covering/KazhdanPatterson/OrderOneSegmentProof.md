# Comparing segment representations in degree one

The module `Langlands.Covering.KazhdanPatterson.OrderOneSegmentProof` proves
`Langlands.KazhdanPatterson.orderOneSegment : OrderOneSegmentStatement.{u}`.
For the covers `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)` by the
trivial group `rootsOfUnity 1 F`, every cuspidal segment `Δ` satisfies four things:

- its step `Δ.val.exponent` is `1`;
- there is an ordinary supercuspidal `A` whose object is isomorphic to the
  projection transport of the first member `Δ.val.member 0`;
- for the ordinary segment `S` with beginning the class of `A` and the same
  length, each ordinary factor `segmentFactor S A i` (the twist of `A` by
  `|det| ^ i`) is isomorphic to the transport of the member `Δ.val.member i`;
- for every central character `ω` and genuine `X` on which the centre acts by
  `ω`, `IsKPSegmentSocle … Δ.val ω X` holds exactly when `IsSegmentSocle S`
  holds for the transport of `X`, and likewise for `IsKPSegmentHead` and
  `IsSegmentHead`.

Every step is stated for a segment presentation `Δ₀ : KPSegment` with an
irreducible quasicuspidal base. The theorem for a cuspidal segment is the
instance at its underlying presentation.

## Declarations

- `orderOneSegmentFirst Δ₀ hi hq`: the ordinary beginning `A ν ^ a`, the twist by
  `|det| ^ a` of the transported base `A` (`orderOneBaseTransport`), where `a` is
  the integer start of `Δ₀`.
- `orderOneLinearSegment Δ₀ hi hq`: the ordinary segment with beginning the class
  of `orderOneSegmentFirst` and the length of `Δ₀`. It is the segment `S` of the
  statement.
- `orderOneSegmentMemberIso`: if `t = s (a + i)`, where `s` is the step of `Δ₀`,
  then the `|det| ^ t` twist of `A` is isomorphic to the transport of the member
  at index `i`.
- `orderOneSegmentFirstIso`: for step one, `orderOneSegmentFirst` is isomorphic to
  the transport of the first member.
- `orderOneLinearCuspidalTwist_twist`: twisting an ordinary supercuspidal object
  by `|det| ^ t` and then by `|det| ^ s` gives the same representation as twisting
  by `|det| ^ (s + t)`.
- `orderOneSegmentFactor_representation`, `orderOneSegmentFactorTwistIso`: the
  ordinary factor at index `i` is the `|det| ^ (i + a)` twist of `A`.
- `orderOneSegmentFactorIso`: for step one, the ordinary factor at index `i` is
  isomorphic to the transport of the member at index `i`.
- `orderOneSegmentFactors_isIrreducible`: the members of `Δ₀` are irreducible.
- `orderOneSegmentInduced_iso`: for step one, the transport of the normalized
  induction of a metaplectic tensor product `τ` of the members is isomorphic to
  the ordinary increasing-order segment product `segmentInduced`.
- `orderOneSegment_compare`: for step one, the covered and ordinary irreducible
  socle and head relations agree on these two induced representations.
- `orderOneSegment_matchCharacter`: if `X` has central character `ω` and is the
  irreducible socle or head of the induction of a metaplectic tensor product of
  the members for some central character, then that tensor product is also one
  for `ω`.
- `orderOneSegment_constituents`: for step one, the covered segment socle and
  head relations for `ω` are the ordinary ones for `orderOneLinearSegment`.
- `orderOneSegment`: the theorem.

## Proofs

**Members.** `orderOneSegmentMemberIso` composes the inverse of
`orderOneRealTwistIso`, which identifies the transport of a covered twist with
the ordinary twist, with the transport of `eqToIso` along the exponent
equation. `orderOneLinearCuspidalTwist_twist` is `Langlands.twist_twist`
followed by `realPowerCharacter_add`. The ordinary factor at `i` is by
definition the `|det| ^ i` twist of the `|det| ^ a` twist of `A`, so it has the
same representation as the `|det| ^ (i + a)` twist. The identity map
(`equivOfRepresentationEq`) is therefore an isomorphism, and for step one
`orderOneSegmentMemberIso` at `t = i + a` finishes `orderOneSegmentFactorIso`.
The members are irreducible by `orderOneBaseTwist_isIrreducible`.

**Induced representations.** `orderOneInduction_iso_product` identifies the
transport of the covered induction with the ordinary normalized product of the
transported members. The normalized product functor applied to the inverse
factor isomorphisms carries this product to `segmentInduced`.
`orderOneConstituents_iff` then shows that projection transport preserves the
irreducible socle and head relations along this isomorphism.

**Constituent relations.** Both sides are existential. `IsKPSegmentSocle`
asks for a map of extensions `m` and a metaplectic tensor product `τ` of the
members for `ω` whose induction has `X` as irreducible socle. `IsSegmentSocle`
asks for a representative of the ordinary beginning. In the forward direction
the ordinary representative is `orderOneSegmentFirst`, which represents the
beginning by definition, and `orderOneSegment_compare` transfers the relation.
In the reverse direction `exists_orderOneMetaplecticTensor` supplies `m₀`, `τ₀`
and some central character `χ₀`. `segmentInducedIsoOfRepresented` moves the
ordinary relation from the given representative to `orderOneSegmentFirst`, and
`orderOneSegment_compare` transfers it to the induction of `τ₀`. Then
`orderOneSegment_matchCharacter`, an instance of
`orderOneMetaplecticTensor_of_constituent`, shows that `τ₀` is a metaplectic
tensor product for `ω`, because the centre acts by `ω` on the nonzero
constituent `X`. The head relation is proved in the same way.

**The theorem.** For a cuspidal segment, `orderOneReducibilityExponent_eq_one`
applied to its base and its exponent hypothesis gives step one. The witness `A`
is `orderOneSegmentFirst`. The three remaining clauses are
`orderOneSegmentFirstIso`, `orderOneSegmentFactorIso` and
`orderOneSegment_constituents`.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local
field*, Proposition 6.10 (p. 1081) gives the covered reducibility exponent, and
§7.1, Definition 7.1 (p. 1082) gives covered segments and the induced
representations `Π(Δ)_ω`. The retained journal PDF is
`kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`, PDF pp. 41–42.
[DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)

Zelevinsky, *Induced representations of reductive p-adic groups II*, §1.11
(p. 175) gives the adjacent reducibility, and §3.1 (p. 180) and §9.1 (p. 197) give
the ordinary segments and their socle and head representations. The retained PDF
is `zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`, PDF pp. 12, 17
and 34. [DOI 10.24033/asens.1379](https://doi.org/10.24033/asens.1379)
