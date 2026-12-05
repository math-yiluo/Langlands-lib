# Segment representations in products of subsegment representations

Let `Δ = [a, b]_ρ` be a segment (`KPSegment`) for the covers
`(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`, and let
`0 < q < b - a + 1`. This module proves, for the subsegments
`Δ.initial q = [a, a + q - 1]_ρ` and `Δ.terminal q = [a + q, b]_ρ`:

* `Z(Δ)_ω ↪ (Z([a, a + q - 1]_ρ) × Z([a + q, b]_ρ))_ω`;
* `(L([a, a + q - 1]_ρ) × L([a + q, b]_ρ))_ω ↠ L(Δ)_ω`.

Here `Z(Δ)_ω` and `L(Δ)_ω` are the socle and the cosocle of the increasing
product `Π(Δ)_ω = (ρν_ρ^a × ⋯ × ρν_ρ^b)_ω`, as defined by Kaplan, Lapid and Zou,
§7.1 (Proposition 7.2). In the Library they are `IsKPSegmentSocle` and
`IsKPSegmentHead`. Products are normalized inductions
(`kpNormalizedInduction`) of metaplectic tensor products
(`IsGenuineMetaplecticTensorProduct`) along the ordered two-block shape
`BlockShape.ofPair (deg Δ.initial q) (deg Δ.terminal q)`. This is the same form as
the products in `KPTwoSegmentProductStatement`. As in that statement, the families
over the two blocks are written with `blockPairFamily`.

## Induction in stages as a hypothesis

`KPProductAssociativityFor hn hA K H c D ε` is the conclusion of
`KPProductAssociativityStatement` for one family of cocycles `K`, one choice of
local splitting data `D` and one faithful coefficient character `ε`. The covers
are `(K s).pointwiseMul (determinantTwist H c)`. The statement concerns a block
shape `C` of `r` and a refinement `S` of its blocks. It takes irreducible genuine
representations `φ i l` on the refined blocks and `X i` on the blocks of `C`,
and metaplectic tensor products `τS i` of the `φ i` on each `S i`, `τC` of the
`X i` on `C` and `τB` of all `φ i l` on the flattened shape `C.flatten S`. Write
`IC` and `IB` for the normalized inductions of `τC` and `τB`.

* If every `X i` embeds in the induction of `τS i`, then `IC` embeds in `IB`.
* If every `X i` is a quotient of the induction of `τS i`, then `IC` is a
  quotient of `IB`.
* If every `X i` is isomorphic to the induction of `τS i`, then `IC ≅ IB`.

`kpProductAssociativityFor_of_statement` derives `KPProductAssociativityFor` from
`KPProductAssociativityStatement` for the Kazhdan–Patterson cocycles
`K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`, with the hypotheses on `H`
and `ψ` of that statement. In that statement the covers are introduced through
`let`. Writing the conclusion for an arbitrary family `K` lets the results below
work with a variable `K`.

## Two-block shapes

`KPProductAssociativityFor.pair` specializes the first two clauses to
`C = BlockShape.ofPair a b` and `S = blockPairFamily Sa Sb` for shapes `Sa` of
`a` and `Sb` of `b`. The representations, maps of extensions, central
characters and tensor products over the two blocks are given separately, as
`XA, mA, ωA, τA` over `a` and `XB, mB, ωB, τB` over `b`. Its conclusion is the
conjunction of the following:

* if `XA` embeds in the induction of `τA` and `XB` in that of `τB`, then the
  induction of `τC` embeds in the induction of `τF` along
  `(BlockShape.ofPair a b).flatten (blockPairFamily Sa Sb)`;
* the same with quotients in place of embeddings.

The families over `Fin 2` are assembled with `Fin.cons`. The hypotheses at each
index come from `blockPairFamily_forall`. That lemma states that a predicate `Q`
on (degree, shape, representation, Levi representation) holds at both indices
of a pair family once it holds at the two components. Because `Q` is a variable
there, the two components are matched argument by argument. Comparing the
expanded statements directly makes Lean reduce the pair families repeatedly
inside the Levi subgroups, and elaboration runs out of time.

## The two theorems

`KPSegment.isSubrepresentation_initialSplit_of_isKPSegmentSocle` takes the
following data:

* irreducibility and quasicuspidality of the base `ρ`;
* `Z`, `ZI` and `ZT` with `IsKPSegmentSocle` for `Δ`, `Δ.initial q` and
  `Δ.terminal q`;
* a metaplectic tensor product `τ` for `ω` of `ZI` and `ZT` along
  `BlockShape.ofPair`.

It concludes that `Z` embeds in the normalized induction of `τ`. The proof:

1. `IsKPSegmentSocle` gives tensor products `τZ`, `τI` and `τT` of the members
   of `Δ`, `Δ.initial q` and `Δ.terminal q`. Their inductions have irreducible
   socles `Z`, `ZI` and `ZT`.
2. `exists_mapData_isGenuineMetaplecticTensorProduct_of_shape_eq` transports
   `τZ` to the flattened refined shape, along `initialSplitShape_flatten` and
   `initialSplitFactors_flatten_heq`. This gives `τB` and an isomorphism `eB` of
   normalized inductions.
3. `ZI` and `ZT` embed in the inductions of `τI` and `τT`
   (`SmoothRep.IsSubrepresentation.of_isIrreducibleSocle`).
   `KPProductAssociativityFor.pair` then embeds the induction of `τ` in that of
   `τB`, and hence, through `eB`, in `Π(Δ)_ω`
   (`SmoothRep.IsSubrepresentation.trans_iso`).
4. `Π(Δ)_ω` has finite length (`kpNormalizedInduction_hasFiniteLength_of_tensor`,
   with `KPSegment.factors_quasicuspidal`). The induction of `τ` is nontrivial
   (`kpNormalizedInduction_nontrivial`), since `τ` is irreducible. So
   `SmoothRep.isSubrepresentation_of_isIrreducibleSocle` embeds the socle `Z` in
   it.

`KPSegment.isQuotient_initialSplit_of_isKPSegmentHead` is the dual statement for
`L`, `LI` and `LT` with `IsKPSegmentHead`: `L` is a quotient of the normalized
induction of a metaplectic tensor product for `ω` of `LI` and `LT`. The proof is
the same, using the quotient clause of `KPProductAssociativityFor.pair`,
`SmoothRep.IsQuotient.trans_iso` and `SmoothRep.isQuotient_of_isIrreducibleHead`.

Both theorems take `KPProductAssociativityFor` as a hypothesis. They are the
covering analogues of the embeddings `Z([a, b]) ↪ Z([a, c]) × Z([c + 1, b])` and
`L([a, c]) × L([c + 1, b]) ↠ L([a, b])` of the linear theory. Embeddings of this
kind enter the arguments of Lapid and Mínguez, Appendix A, which Kaplan, Lapid
and Zou follow in §7.
