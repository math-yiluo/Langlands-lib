# Splitting the uniform shape of a segment into two subsegments

Let `Δ = [a, b]_ρ` be a segment (`KPSegment`) of a representation `ρ` of the
cover of `GL_{r₀}(F)`, with `Δ.length = b - a + 1` members and degree
`deg Δ = (b - a + 1) r₀`. Its representation `Π(Δ)` is induced along the uniform
shape `Δ.shape = (r₀, …, r₀)`. For `0 < q < b - a + 1` the Library defines the
initial subsegment `Δ.initial q = [a, a + q - 1]_ρ`, the terminal subsegment
`Δ.terminal q = [a + q, b]_ρ`, and the two-block shapes:

* `Δ.initialSplitShape q`, which is `(deg Δ.initial q, deg Δ.terminal q)`;
* `Δ.terminalSplitShape q`, which is `(deg Δ.terminal q, deg Δ.initial q)`.

This module refines each of these two-block shapes into the uniform shapes of
the subsegments, and compares the result with `Δ.shape`. Induction in stages
along these refinements expresses `Π(Δ)` through products of representations of
the two subsegments.

## Equal shapes and transport

* `GeneralLinear.BlockShape.ext_of_size`: two block shapes of `r` with the same
  number of blocks and the same block sizes are equal.
* `exists_isGenuineMetaplecticTensorProduct_of_shape_eq` and
  `exists_mapData_isGenuineMetaplecticTensorProduct_of_shape_eq`: let `B = B'`
  be equal block shapes, and let `π` on `B` and `π'` on `B'` be families of
  genuine representations that agree (`HEq π π'`). A metaplectic tensor product
  `τ` of `π` on `B` gives a metaplectic tensor product `τ'` of `π'` on `B'`, and
  their normalized inductions are isomorphic. The first lemma keeps a given map
  of extensions `m'` for `B'`, using
  `isGenuineMetaplecticTensorProduct_iff_of_comparison`. The second produces
  one. Both reduce to the case `B = B'`, `π = π'`, where `τ' = τ`.

## The refinements

* `Δ.initialSplitRefinement q` refines the first block of `Δ.initialSplitShape q`
  by `(Δ.initial q).shape` and the second by `(Δ.terminal q).shape`.
  `Δ.terminalSplitRefinement q` refines the blocks of `Δ.terminalSplitShape q`
  by `(Δ.terminal q).shape` and `(Δ.initial q).shape`. Both are built with
  `blockPairFamily`.
* Every refined block has size `r₀` (`initialSplitRefinement_size`,
  `terminalSplitRefinement_size`), and each refinement has positively many
  blocks (`initialSplitRefinement_length_pos`,
  `terminalSplitRefinement_length_pos`).
* After flattening, the number of blocks is `b - a + 1`
  (`initialSplitShape_flatten_length`, `terminalSplitShape_flatten_length`),
  which is positive (`*_flatten_length_pos`). The flattened shape is `Δ.shape`
  (`initialSplitShape_flatten`, `terminalSplitShape_flatten`), by
  `BlockShape.ext_of_size`.

## The families of members

* `Δ.initialSplitFactors q` is the family over the refined blocks of
  `Δ.initialSplitShape q` whose first block carries the members
  `ρν_ρ^a, …, ρν_ρ^{a+q-1}` of `Δ.initial q` (`(Δ.initial q).factors`) and whose
  second block carries the members `ρν_ρ^{a+q}, …, ρν_ρ^b` of `Δ.terminal q`.
* `Δ.terminalSplitFactorsDown q` is the family over the refined blocks of
  `Δ.terminalSplitShape q` whose first block carries the members of
  `Δ.terminal q` in decreasing order, `ρν_ρ^b, …, ρν_ρ^{a+q}`
  (`(Δ.terminal q).factorsDown`), and whose second block carries those of
  `Δ.initial q` in decreasing order.
* If the base `ρ` is irreducible, all members of both families are irreducible
  (`initialSplitFactors_isIrreducible`,
  `terminalSplitFactorsDown_isIrreducible`, from `KPSegment.member_isIrreducible`).
* Read along the flattened shape through `finSigmaFinEquiv`, the first family is
  `Δ.factors`, the members of `Δ` in increasing order
  (`initialSplitFactors_flatten_heq`). The second is `Δ.factorsDown`, the members
  in decreasing order (`terminalSplitFactorsDown_flatten_heq`). Both statements
  are heterogeneous equalities, since the index types are equal only through
  `initialSplitShape_flatten_length` and `terminalSplitShape_flatten_length`.
  The proofs identify the index of each refined block with the position of the
  corresponding member in `Δ`, using `KPSegment.terminal_member`.

In the notation of Kaplan, Lapid and Zou, §7.1, this module gives the identities
`Π(Δ) = Π([a, a + q - 1]_ρ) × Π([a + q, b]_ρ)` for the increasing products and
`←Π(Δ) = ←Π([a + q, b]_ρ) × ←Π([a, a + q - 1]_ρ)` for the decreasing products,
at the level of block shapes and families. These identities are used together
with induction in stages.
