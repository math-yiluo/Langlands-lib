# Regrouping and reversing enumerations of genuine multisegments

This module gives the combinatorics of enumerations (`KPMultisegmentOrdering`) used to
compare ordered products of genuine segment representations: concatenating enumerations
along a block shape, reversing an enumeration, and grouping a list of cuspidal segments
into consecutive groups. It also records that normalized induction does not see how two
equal block shapes were reached. The setting is the one of `KPMultisegmentEnumeration`:
a nonarchimedean local field `F`, a family of central two-cocycles `K s` of
`GL_s(F)` with values in the `n`-th roots of unity, twisted by `determinantTwist H c`,
local splitting data `D s` and a faithful coefficient character `ε`. The declarations are
in the namespace `Langlands.KazhdanPatterson`.

These constructions are internal to the Library. They implement the bookkeeping behind
the comparison of products along different enumerations in Kaplan, Lapid and Zou,
*Classification of irreducible representations of metaplectic covers of the general
linear group over a non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, Theorem 7.5: the associativity of products (Proposition 5.2(4), relation
(5.3)) applies to consecutive groups of factors, and the commutation of an irreducible
product of two factors (Proposition 5.2(5)) exchanges two adjacent factors, which here is
reversing a group of two.

## Induction along equal shapes

`kpInduced_iso_of_shape_eq` takes block shapes `B` and `B'` of `r` with `B = B'`,
families `π` and `π'` of genuine representations of the blocks that agree position by
position (as heterogeneous equalities, since the block sizes are only propositionally
equal), the factors `π'` irreducible, comparison data `m`, `m'` for the two block Levi
cocycles, a central character `ω`, and metaplectic tensor products `τ` of `π` along `B`
and `τ'` of `π'` along `B'` at `ω` (`IsGenuineMetaplecticTensorProduct`). It also takes
the hypotheses of the Hilbert-type pairing used in the Library: `H` is skew
(`H b a = (H a b)⁻¹`), its radical consists of the `n`-th powers, and the twisted cocycle
restricts to `torusPairing H c` on the diagonal torus. The conclusion is that the
normalized inductions (`kpNormalizedInduction`) of `τ` along `B` and of `τ'` along `B'` are
isomorphic.

Proof. After substituting `B' = B`, the heterogeneous equalities give `π = π'`. The
identity isomorphisms make the two families blockwise weakly equivalent
(`KPBlockwiseWeaklyEquivalent`, via `isKPWeaklyEquivalent_of_iso`), and
`kpInduced_iso_of_weakBlockEquivalence` gives the isomorphism of the inductions.

## Concatenation and reversal

In the namespace `KPMultisegmentOrdering`:

- `ext_of_ofFn_eq`: two enumerations of the same total degree with the same list of
  segments `List.ofFn d.segments` are equal. Proof: the lengths agree, and
  `List.ofFn_injective` gives equal segment functions.
- `flatten C e`: for a block shape `C` of `r` and enumerations `e i` of degree `C.size i`,
  the enumeration of degree `r` listing the segments of `e 0`, then those of `e 1`, and
  so on. Positions are indexed through `finSigmaFinEquiv`; the degrees add up to `r` by
  summing over the sigma type and using `C.sum_eq`.
- `shape_flatten`: the shape of `flatten C e` is `C.flatten (fun i => (e i).shape)`
  (definitional).
- `ofFn_flatten`: the list of `flatten C e` is the concatenation of the lists of the
  `e i`, by `FiniteConcatenation.ofFn_finSigmaFinEquiv`.
- The reversed enumeration `KPMultisegmentOrdering.reverse d` (position `i` holds
  `d.segments i.rev`) is defined in `KPMultisegmentDualAssembly`, which this module
  imports. The next three lemmas are about it.
- `shape_reverse`: its shape is `d.shape.reverse` (definitional).
- `ofFn_reverse`: its list is the reversed list.
- `reverse_eq_self_of_length_eq_one`: an enumeration with one position is its own reverse.

## Grouped lists

- `KPMultisegment.degree_coe`: the degree of the multisegment of a list is the sum of the
  degrees of its members.
- `KPMultisegment.sum_degree_flatten`: for a list `gs` of lists of cuspidal segments, the
  sum of the degrees of the members of `gs` is the degree of their concatenation
  (induction on `gs`).
- `kpGroupShape gs hne hsum`: for nonempty groups `gs` whose degrees sum to `r`, the block
  shape of `r` whose blocks are the degrees of the groups. A block is positive because a
  nonempty group contains a segment of positive degree.
- `kpGroupOrdering gs hne hsum i`: the enumeration of the `i`-th group in its given order
  (`KPMultisegmentOrdering.ofList`).
- `ofFn_flatten_kpGroupOrdering`: concatenating the group enumerations lists
  `gs.flatten`.
- `ofFn_flatten_reverse_kpGroupOrdering`: concatenating the reversed group enumerations
  lists `(gs.map List.reverse).flatten`.

## Isolating an adjacent pair

`KPMultisegmentOrdering.exists_flatten_of_adjacent` takes an enumeration `d` whose list
is `s ++ a :: b :: t`. It gives a block shape `C` and enumerations `e i` with
`flatten C e = d`, such that the concatenation of the reversed `e i` lists
`s ++ b :: a :: t`, and each `e i` lists either a single segment or `[a, b]`.

Proof. Take the groups `[x]` for `x` in `s`, then `[a, b]`, then `[x]` for `x` in `t`
(the private lemma `flatten_map_singleton` joins singletons back to the list). Their
degrees sum to `r` by `KPMultisegment.sum_degree_flatten` and the degree of `d`. With
`C = kpGroupShape` and `e = kpGroupOrdering`, `ext_of_ofFn_eq` and
`ofFn_flatten_kpGroupOrdering` give `flatten C e = d`;
`ofFn_flatten_reverse_kpGroupOrdering` gives the exchanged list, since a reversed
singleton is itself.
