# Weak cuspidal supports of products of subrepresentations of cuspidal inductions

Kaplan, Lapid and Zou, §5.4 (printed pp. 1070–1071), define the weak cuspidal support of an
irreducible genuine representation `π` from an embedding of `π` into the normalized parabolic
induction of a quasicuspidal representation of a covered Levi subgroup: it is the multiset of
the weak classes of the blocks. When `π` lies in a product of representations `X i`, each a
subrepresentation of a product of quasicuspidal representations `φ i l`, associativity of
parabolic induction embeds `π` into the induction of the concatenated family `(φ i l)_(i, l)`,
so every weak cuspidal support of `π` is the multiset of the weak classes of the `φ i l`. For
the representations `Z(Δ)` of cuspidal segments `Δ`, which embed into the product of the members
of `Δ`, this shows that the weak cuspidal supports of an irreducible product of `Z(Δ₁)` and
`Z(Δ₂)` consist of weak classes of members of `Δ₁` and `Δ₂`. This is the support computation used
to verify that a cuspidal representation does not occur in the weak cuspidal support of such a
product in the proof of Proposition 7.4 of the source.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`; the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`; `D s` gives it the topology of a
local split extension, and `ε` is a faithful character of `rootsOfUnity n F`.
`KPProductCalculus` (module `KPProductExchangeStep`) bundles the product calculus of the family:
associativity of products, the skew law and radical of `H`, the torus formula and trivial
comparison cochains for block shapes. `KPTensorFactorsFor` (module
`KPWeakCuspidalSupportUniform`) says that a metaplectic tensor product determines the weak
classes of its factors. `IsKPInducedProduct … B hB φ ω P` (module `KPInducedProduct`) says that
`P` is the normalized induction along the block shape `B` of a metaplectic tensor product of
the family `φ` for the central character `ω`.

## Declarations

- `prod_kpBlockScalar_flatten`: the product over the blocks of a flattened shape `C.flatten S`
  of the block scalars of the concatenated family is the double product of the scalar power
  values `kpScalarPowerValue (φ i l) a`.
- `flatten_length_pos`: a flattened shape of a nonempty shape refined by nonempty shapes is
  nonempty.
- `KPProductCalculus.isKPWeakCuspidalSupport_eq_flatten`: let `C` be a nonempty block shape of
  `r` refined by nonempty shapes `S i` all of whose blocks have size `d`, `φ i l` irreducible
  quasicuspidal genuine representations, `I i` a product of `(φ i l)_l` along `S i`, `X i` an
  irreducible subrepresentation of `I i`, `P` a product of `(X i)_i` along `C` at `ω` and `π` an
  irreducible subrepresentation of `P`. Then every weak cuspidal support `T` of `π` equals the
  multiset of the weak classes of the concatenated family `(φ i l)_(i, l)`, indexed through
  `finSigmaFinEquiv`.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_flatten`: in the same situation, every class
  in a weak cuspidal support of `π` is the weak class of some `φ i l`.
- `IsKPSegmentSocle.exists_isKPInducedProduct`: a representation `Z` with
  `IsKPSegmentSocle … Δ ω Z` is irreducible and is a subrepresentation of a product of the
  members of `Δ` along the segment shape `Δ.shape` at `ω`.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_pair`: let `Ya ⊆ Ia` and `Yb ⊆ Ib` be
  irreducible subrepresentations of products of irreducible quasicuspidal families `φa`, `φb`
  along shapes `Sa`, `Sb` of `a` and `b` whose blocks all have size `d`, and let `X` be an
  irreducible product of `(Ya, Yb)` along the pair shape `(a, b)`. Every class in a weak
  cuspidal support of `X` is the weak class of some `φa l` or of some `φb l`.
- `KPCuspidalSegment.factors_quasicuspidal`: the members of a cuspidal segment, as the family
  over the blocks of its segment shape, are quasicuspidal.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_segmentPair_of_induced`: the previous theorem
  for the members of two cuspidal segments `Δ₁`, `Δ₂` whose bases have the same rank, with
  chosen products `I₁ ⊇ Y` and `I₂ ⊇ Y'` of their members.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_segmentPair`: let `Δ₁` and `Δ₂` be cuspidal
  segments whose bases are representations of covers of the same `GL_d(F)`, let `Y` and `Y'`
  satisfy `IsKPSegmentSocle` for `Δ₁` and `Δ₂`, and let `X` be an irreducible product of
  `(Y, Y')` along `(deg Δ₁, deg Δ₂)`. Every class in a weak cuspidal support of `X` is the weak
  class of a member of `Δ₁` or of a member of `Δ₂`.
- `KPWeakSupportInSegmentMembers Δ₁ Δ₂ X` (definition): every class in every weak cuspidal
  support of the genuine representation `X` is the weak class of a member of `Δ₁` or of a
  member of `Δ₂`.
- `KPProductCalculus.kpWeakSupportInSegmentMembers`: in the situation of the previous theorem,
  `KPWeakSupportInSegmentMembers Δ₁ Δ₂ X` holds.

## Proofs

- `prod_kpBlockScalar_flatten`: reindex the product along `finSigmaFinEquiv` and split the
  product over the sigma type.
- `flatten_length_pos`: the length of `C.flatten S` is `∑ i, (S i).length`, and the summand at
  the first block is positive.
- `KPProductCalculus.isKPWeakCuspidalSupport_eq_flatten`: the central character `ω` of `P` is
  compatible with the block scalars of `(X i)_i` (`IsKPInducedProduct.blockScalar`), and the
  scalar power values of each `X i` are the products of those of its factors `φ i l`, because
  `X i` lies in the product `I i`. Hence `ω` is compatible with the concatenated family, and
  `KPProductCalculus.exists_isKPInducedProduct` gives a product `Q` of that family along the
  flattened shape at `ω`. Associativity (`KPProductAssociativityFor.isKPInducedProduct`)
  embeds `P` into `Q`, so `π` embeds into the normalized induction of the metaplectic tensor
  product `τ` underlying `Q`. That `τ` is quasicuspidal on the covered Levi
  (`isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct`), and all blocks of the
  flattened shape have size `d`, so `IsKPWeakCuspidalSupport.eq_of_size_eq` identifies `T`.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_flatten`: rewrite `T` by the previous theorem
  and read off a preimage under `Multiset.map`.
- `IsKPSegmentSocle.exists_isKPInducedProduct`: `Z` is the irreducible socle of the normalized
  induction of a metaplectic tensor product of the members of `Δ`; that induction is a product
  (`IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct`), and an irreducible socle is
  irreducible and a subrepresentation.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_pair`: apply
  `KPProductCalculus.mem_isKPWeakCuspidalSupport_flatten` with `C` the pair shape `(a, b)`,
  `S` the pair `(Sa, Sb)` (`blockPairFamily`) and `φ` the families `φa`, `φb` placed over its
  two blocks; the block-wise hypotheses are checked on the two blocks, and the resulting index
  lies in the first or the second block.
- `KPCuspidalSegment.factors_quasicuspidal`: `KPSegment.member_quasicuspidal`.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_segmentPair_of_induced`: apply
  `KPProductCalculus.mem_isKPWeakCuspidalSupport_pair` with `Sa`, `Sb` the segment shapes, whose
  blocks have the rank of the bases, and `φa`, `φb` the members of `Δ₁`, `Δ₂`, which are
  irreducible (`KPSegment.member_isIrreducible`) and quasicuspidal.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_segmentPair`: choose the products `I₁`, `I₂`
  by `IsKPSegmentSocle.exists_isKPInducedProduct` and apply the previous theorem.
- `KPProductCalculus.kpWeakSupportInSegmentMembers`: unfold the definition and apply
  `KPProductCalculus.mem_isKPWeakCuspidalSupport_segmentPair`.
