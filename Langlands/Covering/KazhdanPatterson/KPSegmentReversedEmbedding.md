# Segment representations and products in decreasing order

Let `Δ = [a, b]_ρ` be a segment (`KPSegment`) for the covers
`(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`, and let
`0 < q < b - a + 1`. The module `KPSegmentEmbedding` proves
`Z(Δ)_ω ↪ Z([a, a + q - 1]_ρ) × Z([a + q, b]_ρ)` and
`L([a, a + q - 1]_ρ) × L([a + q, b]_ρ) ↠ L(Δ)_ω` from the increasing product
`Π(Δ)_ω = (ρν_ρ^a × ⋯ × ρν_ρ^b)_ω`. This module proves the two statements with
the subsegments in the opposite order:

* `(Z([a + q, b]_ρ) × Z([a, a + q - 1]_ρ))_ω ↠ Z(Δ)_ω`;
* `L(Δ)_ω ↪ (L([a + q, b]_ρ) × L([a, a + q - 1]_ρ))_ω`.

They come from the decreasing product
`Π'(Δ)_ω = (ρν_ρ^b × ⋯ × ρν_ρ^a)_ω`. By Kaplan, Lapid and Zou, Proposition 7.2,
`Z(Δ)_ω` is the irreducible cosocle of `Π'(Δ)_ω` and `L(Δ)_ω` is its irreducible
socle. Products are normalized inductions (`kpNormalizedInduction`) of
metaplectic tensor products (`IsGenuineMetaplecticTensorProduct`) along
`BlockShape.ofPair (deg Δ.terminal q) (deg Δ.initial q)`, which is
`Δ.terminalSplitShape q`. As in `KPTwoSegmentProductStatement`, the families
over the two blocks are written with `blockPairFamily`.

## Definitions

`IsKPSegmentReversedHead hn hA K H c D ε Δ ω Z` holds when, for some map of
extensions `m` and some metaplectic tensor product `τ'` for `ω` of the
decreasing family `Δ.factorsDown = (ρν_ρ^b, …, ρν_ρ^a)` on the covered Levi of
`Δ.shape`, `Z` is the irreducible head (`IsIrreducibleHead`) of the normalized
induction of `τ'`. `IsKPSegmentReversedSocle` is the same with the irreducible
socle (`IsIrreducibleSocle`). These are the decreasing-product counterparts of
`IsKPSegmentSocle` and `IsKPSegmentHead`, which use the increasing family
`Δ.factors`. They are stated for an arbitrary family of cocycles `K`, like the
results of `KPSegmentEmbedding`.

## The two embedding theorems

`KPSegment.isQuotient_terminalSplit_of_isKPSegmentReversedHead` takes the
following data:

* `KPProductAssociativityFor hn hA K H c D ε`, the conclusion of
  `KPProductAssociativityStatement` for the family `K` (see `KPSegmentEmbedding`);
* irreducibility and quasicuspidality of the base `ρ`;
* `Z`, `ZT` and `ZI` with `IsKPSegmentReversedHead` for `Δ`, `Δ.terminal q` and
  `Δ.initial q`;
* a metaplectic tensor product `τ` for `ω` of `ZT` and `ZI` along
  `BlockShape.ofPair (deg Δ.terminal q) (deg Δ.initial q)`.

It concludes that `Z` is a quotient of the normalized induction of `τ`. The
proof:

1. The hypotheses give tensor products `τZ`, `τT` and `τI` of the decreasing
   families of `Δ`, `Δ.terminal q` and `Δ.initial q`, whose inductions have
   irreducible heads `Z`, `ZT` and `ZI`.
2. `exists_mapData_isGenuineMetaplecticTensorProduct_of_shape_eq` transports
   `τZ` to the flattened refined shape, along `terminalSplitShape_flatten` and
   `terminalSplitFactorsDown_flatten_heq` (`KPSegmentSplitRefinement`): the
   decreasing family of `Δ` is the decreasing family of `Δ.terminal q` followed
   by that of `Δ.initial q`. This gives `τB` and an isomorphism `eB` of
   normalized inductions.
3. `ZT` and `ZI` are quotients of the inductions of `τT` and `τI`
   (`SmoothRep.IsQuotient.of_isIrreducibleHead`). The quotient clause of
   `KPProductAssociativityFor.pair` makes the induction of `τ` a quotient of
   that of `τB`, and hence, through `eB`, of `Π'(Δ)_ω`
   (`SmoothRep.IsQuotient.trans_iso`).
4. `Π'(Δ)_ω` has finite length (`kpNormalizedInduction_hasFiniteLength_of_tensor`,
   with `KPSegment.member_quasicuspidal`), and the induction of `τ` is nontrivial
   (`kpNormalizedInduction_nontrivial`). So
   `SmoothRep.isQuotient_of_isIrreducibleHead` makes the head `Z` a quotient of
   it.

`KPSegment.isSubrepresentation_terminalSplit_of_isKPSegmentReversedSocle` is the
dual statement for `L`, `LT` and `LI` with `IsKPSegmentReversedSocle`: `L` embeds
in the normalized induction of a metaplectic tensor product for `ω` of `LT` and
`LI`. The proof is the same, with the subrepresentation clause of
`KPProductAssociativityFor.pair`, `SmoothRep.IsSubrepresentation.trans_iso` and
`SmoothRep.isSubrepresentation_of_isIrreducibleSocle`.

## The Kazhdan–Patterson family

For the covers `K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` with the
hypotheses of `KPSegmentSocleHeadStatement` on `H` and `ψ`, and a segment with
irreducible quasicuspidal base and its reducibility exponent:

* `IsKPSegmentSocle.isKPSegmentReversedHead`: if `Z` satisfies
  `IsKPSegmentSocle`, it satisfies `IsKPSegmentReversedHead`;
* `IsKPSegmentHead.isKPSegmentReversedSocle`: if `L` satisfies
  `IsKPSegmentHead`, it satisfies `IsKPSegmentReversedSocle`.

Both take `KPSegmentSocleHeadStatement` (Kaplan, Lapid and Zou, Proposition 7.2)
as a hypothesis. For `Z`, take the map of extensions `m` and the tensor product
`τ` of `Δ.factors` that witness `IsKPSegmentSocle`.
`IsGenuineMetaplecticTensorProduct.exists_segment_factorsDown` gives a tensor
product `τ'` of `Δ.factorsDown` for the same `m` and `ω`. Proposition 7.2 gives an
irreducible `Z'` that is the socle of the induction of `τ` and the head of the
induction of `τ'`. Two irreducible socles of the same representation are
equivalent (`IsIrreducibleSocle.nonempty_equiv_of_subrepresentation`), and an
equivalence of the target preserves an irreducible head
(`IsIrreducibleHead.of_targetEquiv`). So `Z` is the head of the induction of
`τ'`. The proof for `L` is dual
(`IsIrreducibleHead.nonempty_equiv_of_quotient`,
`IsIrreducibleSocle.of_targetEquiv`).

These are covering analogues of
`Z([a + q, b]) × Z([a, a + q - 1]) ↠ Z([a, b])` and
`L([a, b]) ↪ L([a + q, b]) × L([a, a + q - 1])` of the linear theory. Maps of this kind enter the arguments of Lapid and Mínguez, Appendix A, which
Kaplan, Lapid and Zou follow in §7.
