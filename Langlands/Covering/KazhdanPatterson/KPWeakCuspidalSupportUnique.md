# Uniqueness of the weak cuspidal support

Kaplan, Lapid and Zou, §5.4 (printed pp. 1070–1071), attach to an irreducible genuine
representation `π` of a cover of `GL_r(F)` its weak cuspidal support `WCusp(π)`. One embeds `π`
into the normalized parabolic induction of an irreducible quasicuspidal representation
`(ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω` of a covered standard Levi subgroup, and `WCusp(π)` is the multiset
`[ρ₁] + ⋯ + [ρₖ]` of the weak equivalence classes of the blocks. That this multiset does not
depend on the embedding follows from two facts. First, the cuspidal pair is unique up to
association (Proposition 5.6 of the source, `kpCuspidalSupport`). Second, a Weyl conjugate of a
metaplectic tensor product has the permuted factors up to weak equivalence (Proposition 4.13,
printed p. 1067, in the form `kpWeakClassOf_eq_of_conjugate`).

This module proves that uniqueness for blocks of any sizes. It then uses it for products: in an
irreducible product of representations `Z(Δ₁)` and `Z(Δ₂)` of two cuspidal segments, every
weak class in the weak cuspidal support is the class of a member of `Δ₁` or of `Δ₂`. The bases
of `Δ₁` and `Δ₂` may have different ranks. The module `KPProductWeakSupport` proves the same
conclusions when all blocks have one common size `d`, under the hypothesis `KPTensorFactorsFor`.
The uniqueness theorem here does not need that hypothesis.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`. The cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, written `𝒢 s` in the Lean file. `D s`
gives this cover the topology of a local split extension, and `ε` is a faithful character of
`rootsOfUnity n F`. `IsKPWeakCuspidalSupport hn hA K H c D ε π S` (module
`KPWeakCuspidalSupport`) says that `S` is the multiset of the weak classes of some quasicuspidal
datum into whose normalized induction `π` embeds. `KPProductCalculus` (module
`KPProductExchangeStep`) bundles the product calculus of the family: associativity of products,
the skew law and radical of `H`, the torus formula and trivial comparison cochains for block
shapes. `IsKPInducedProduct … B hB φ ω P` (module `KPInducedProduct`) says that `P` is the
normalized induction along the block shape `B` of a metaplectic tensor product of the family
`φ` with central character `ω`.

## Declarations

- `kpWeakClassMultiset hn K H c D ε B ρs hρs`: the multiset `[ρ₁] + ⋯ + [ρₖ]` of the weak
  classes of a family `ρs` of irreducible genuine representations over the blocks of a block
  shape `B`.
- `isKPWeakCuspidalSupport_of_datum`: if an irreducible `π` embeds into the normalized induction
  along `B` of an irreducible quasicuspidal metaplectic tensor product of `ρs`, then
  `kpWeakClassMultiset … B ρs hρs` is a weak cuspidal support of `π`.
- `IsKPWeakCuspidalSupport.eq_of_datum`: in the same situation, with `π` irreducible, every weak
  cuspidal support `S` of `π` equals `kpWeakClassMultiset … B ρs hρs`. The blocks of `B` may
  have any sizes.
- `IsKPWeakCuspidalSupport.unique`: an irreducible genuine representation has at most one weak
  cuspidal support.
- `KPProductCalculus.isKPWeakCuspidalSupport_eq_flatten_anySizes`: let `C` be a nonempty block
  shape of `r`, refined by nonempty shapes `S i` with blocks of any sizes. Let `φ i l` be
  irreducible quasicuspidal genuine representations, `I i` a product of `(φ i l)_l` along
  `S i`, `X i` an irreducible subrepresentation of `I i`, `P` a product of `(X i)_i` along `C`
  at `ω`, and `π` an irreducible subrepresentation of `P`. Then every weak cuspidal support of
  `π` is the multiset of the weak classes of the concatenated family `(φ i l)_(i, l)`, indexed
  by the blocks of `C.flatten S`.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_flatten_anySizes`: in the same situation,
  every class in a weak cuspidal support of `π` is the weak class of some `φ i l`.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_pair_anySizes`: let `X` be an irreducible
  product of `(Ya, Yb)` along the pair shape `(a, b)`, where `Ya` and `Yb` are irreducible
  subrepresentations of products `Ia` and `Ib` of irreducible quasicuspidal representations
  `φa l` and `φb l` along shapes `Sa` and `Sb` with blocks of any sizes. Every class in a weak
  cuspidal support of `X` is the weak class of some `φa l` or of some `φb l`.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_segmentPair_anyRanks`: let `Δ₁` and `Δ₂` be
  cuspidal segments whose bases may have different ranks, `Y` and `Y'` representations `Z(Δ₁)`
  and `Z(Δ₂)` (`IsKPSegmentSocle`), and `X` an irreducible product of `(Y, Y')` along
  `(deg Δ₁, deg Δ₂)`. Every class in a weak cuspidal support of `X` is the weak class of a
  member of `Δ₁` or of a member of `Δ₂`.
- `KPProductCalculus.kpWeakSupportInSegmentMembers_anyRanks`: in the same situation,
  `KPWeakSupportInSegmentMembers Δ₁ Δ₂ X` holds (the predicate of the module
  `KPProductWeakSupport`), without assuming that the bases have equal rank.

## Proofs

- `isKPWeakCuspidalSupport_of_datum`: the datum `(B, ρs, ρ)` witnesses the definition of
  `IsKPWeakCuspidalSupport`.
- `IsKPWeakCuspidalSupport.eq_of_datum`: unfold `S` as the multiset of a second datum
  `(C, ρs'', ρ'')` into whose induction `π` embeds. `π` is then a common irreducible subquotient
  of the two inductions, so `kpCuspidalSupport` makes the two cuspidal data associated
  (`KPCuspidalDataAssociated`): there are a permutation `w` and an element `g` of the cover
  lying over the permutation matrix of `w`, such that `x ↦ g⁻¹ x g` maps the covered Levi of
  `C` onto that of `B` and the conjugate `x ↦ ρ(g⁻¹ x g)` is isomorphic to `ρ''`. Projecting
  to `GL_r(F)`, the permutation matrix of `w` conjugates the standard Levi of `B` onto that of
  `C` (`ConjugatesLevi`). `kpWeakClassOf_eq_of_conjugate` then identifies the weak class of
  each `ρs i` with that of the factor of `ρs''` at the image of `i` under the block map of
  `w`. That block map is a bijection (`TotalConjugatingCount.blockMap_bijective`), so the two
  multisets agree after reindexing (`Multiset.map_univ_val_equiv`).
- `IsKPWeakCuspidalSupport.unique`: unfold one support as the multiset of a datum and apply
  `IsKPWeakCuspidalSupport.eq_of_datum` to the other.
- `KPProductCalculus.isKPWeakCuspidalSupport_eq_flatten_anySizes`: this follows the proof of
  `KPProductCalculus.isKPWeakCuspidalSupport_eq_flatten` in `KPProductWeakSupport`. The central
  character `ω` of `P` is compatible with the block scalars of `(X i)_i`
  (`IsKPInducedProduct.blockScalar`). The scalar power values of each `X i` are the products of
  those of its factors `φ i l`, because `X i` lies in the product `I i`. Hence `ω` is
  compatible with the concatenated family, and `KPProductCalculus.exists_isKPInducedProduct`
  gives a product `Q` of that family along the flattened shape at `ω`. Associativity
  (`KPProductAssociativityFor.isKPInducedProduct`) embeds `P` into `Q`, so `π` embeds into the
  normalized induction of the metaplectic tensor product `τ` underlying `Q`. That `τ` is
  quasicuspidal on the covered Levi (`isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct`),
  and `IsKPWeakCuspidalSupport.eq_of_datum` identifies the support. It replaces
  `IsKPWeakCuspidalSupport.eq_of_size_eq`, so no condition on the block sizes is needed.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_flatten_anySizes`: rewrite the support by the
  previous theorem and read off a preimage under `Multiset.map`.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_pair_anySizes`: apply the previous theorem with
  `C` the pair shape `(a, b)`, `S` the pair `(Sa, Sb)` (`blockPairFamily`) and `φ` the families
  `φa`, `φb` placed over its two blocks. The block-wise hypotheses are checked on the two
  blocks, and the resulting index lies in the first or the second block.
- `KPProductCalculus.mem_isKPWeakCuspidalSupport_segmentPair_anyRanks`: choose products `I₁`
  and `I₂` of the members of `Δ₁` and `Δ₂` containing `Y` and `Y'`
  (`IsKPSegmentSocle.exists_isKPInducedProduct`). Then apply the previous theorem with `Sa`,
  `Sb` the shapes of the segments and `φa`, `φb` their members, which are irreducible
  (`KPSegment.member_isIrreducible`) and quasicuspidal (`KPCuspidalSegment.factors_quasicuspidal`).
- `KPProductCalculus.kpWeakSupportInSegmentMembers_anyRanks`: unfold the definition and apply
  the previous theorem.
