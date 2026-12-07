# Jacquet tails of products of segment heads with a common first member

Module `Langlands.Covering.KazhdanPatterson.KPSegmentGroupHeadJacquetTail`.

## Setting

Kazhdan–Patterson covers of `GL_s(F)` given by the family of cocycles
`(K s).pointwiseMul (determinantTwist H c)` with local splitting data `D s`, genuine with respect
to the faithful character `ε` of `μ_n`. Let `d` be an ordering of a multisegment of rank `N * d₀`
(`KPMultisegmentOrdering`) whose segments `Δ₁, …, Δ_k` all have cuspidal rank `d₀ > 0`; `N` is
the total number of members of the segments. Let `y` be a weak equivalence class (`KPWeakClass`),
and assume that every segment of `d` begins with a member of class `y`
(`KPMultisegmentOrdering.HasCommonFirstClass d y`). Let `P` be the product
`L(Δ₁) × ⋯ × L(Δ_k)` of the heads of the segments along `d` for a central character `ω`
(`KPMultisegmentOrdering.IsCosocleProduct`).

This module is the counterpart, for products of heads, of the module `KPSegmentGroupJacquetTail`
(products of socles of segments with a common last member). The word of the head `L(Δ)` is read
in decreasing order (`KPCuspidalSegment.weakWordDown`, module `KPMultisegmentHeadJacquetWords`),
so it ends with the class of the **first** member of `Δ`, and the arguments of that module apply
with first members in place of last members. The main result is the tail condition of Kaplan,
Lapid and Zou, Lemma 5.8 (`KPJacquetTailAvoids`):

> **`KPMultisegmentOrdering.kpJacquetTailAvoids_of_isCosocleProduct`.** If `P` is irreducible and
> `y ∉ T`, then `KPJacquetTailAvoids P T`: no weak cuspidal support of `P` is contained in `T`,
> and for every composition `(b, t)` of `N * d₀` with positive parts and every subquotient `σ` of
> the normalized Jacquet module of `P` along `(b, t)` that is a metaplectic tensor product
> `(σ₁ ⊗ σ₂)_ω'` of irreducible representations, no weak cuspidal support of `σ₂` is contained
> in `T`.

The theorems about orderings take as hypotheses `KPHeadIsReversedSocle` (every head `L(Δ)_ω` is
the socle `Z(Δ.reverse)_ω` of the reversed segment), `KPTensorFactorsFor`, skew-symmetry and
radical of `H`, the diagonal values of the cocycles, and comparison data `hmap` with trivial
cochains `hcochain`.

## Declarations

* `mem_last_of_getLast?_flatten_ofFn'`, `exists_second_block_of_getLast?_ofFn'` (private): copies
  of the private list lemmas of `KPSegmentGroupJacquetTail`. If the concatenation of words
  `L 0, …, L m` has last letter `x` and `L m` is nonempty, then `x ∈ L m`; for a function `G` on
  the positions of the flattening of a refinement `S` of the two-block shape `(b, t)`, if
  `List.ofFn G` has last letter `x`, then `x = G (flattenBlockEquiv S ⟨1, j⟩)` for some position
  `j` of the second block.
* `KPMultisegmentOrdering.HasCommonFirstClass d y` (definition): for every segment `Δ` of `d`, the
  first member of `Δ` (position `0`) has weak class `y` (`KPCuspidalSegment.memberWeakClass`).
  This is the weak-class form of grouping the segments by their initial extremity.
* `KPCuspidalSegment.weakWordDown_getLast?`: the decreasing word of a cuspidal segment ends with
  the class of its first member.
* `KPMultisegmentOrdering.map_cuspidalFactorsDown_eq_cuspidalWord`: the multiset of the weak
  classes of the entries of `d.cuspidalFactorsDown` is the multiset of the letters of
  `d.cuspidalWord`. Proof: reversing the positions inside each block
  (`Equiv.sigmaCongrRight` of `Fin.revPerm`, conjugated by `d.shape.flattenBlockEquiv`) is a
  permutation of the positions of the cuspidal shape carrying one list of classes to the other
  (`Fin.val_rev`, `Multiset.map_univ_val_equiv`).
* `KPMultisegmentOrdering.cuspidalJacquetWord_getLast?_eq_head`: on the uniform shape
  `(d₀, …, d₀)`, if the normalized Jacquet module of `P` has a nonzero morphism to a metaplectic
  tensor product of irreducible quasicuspidal `π i`, then the last `π i` has class `y`. The word of
  the `π i` interleaves the decreasing segment words
  (`cuspidalJacquetWord_isWordInterleaving_head`), each of which ends with `y`
  (`IsWordInterleaving.getLast?_eq`).
* `KPMultisegmentOrdering.getLast?_eq_of_kpNormalizedJacquet_hom_head`: the same for any block
  shape all of whose blocks have size `d₀`, which is the uniform shape
  (`Classification.SegmentSocleJacquetReduction.eq_uniform_of_size_eq`).
* `KPMultisegmentOrdering.isKPWeakCuspidalSupport_eq_of_isCosocleProduct`: if `P` is irreducible
  (positive rank, segments of cuspidal rank `d₀`), every weak cuspidal support of `P` is the
  multiset of the classes of the entries of `d.cuspidalFactorsDown`. Proof: `P` is a
  subrepresentation of the normalized induction from the cuspidal shape of a metaplectic tensor
  product `X` of `d.cuspidalFactorsDown` (`exists_injective_kpLeviInduction_of_isCosocleProduct`
  and `kpNormalizedInductionShapeIso`, read back along `kpWholeLeviEquiv`); `X` is quasicuspidal
  (`kpMetaplecticTensor_quasicuspidal`); `IsKPWeakCuspidalSupport.eq_of_size_eq` concludes.
* `KPMultisegmentOrdering.isKPWeakCuspidalSupport_eq_cuspidalWord_of_isCosocleProduct`: under the
  same hypotheses, every weak cuspidal support of `P` is the multiset of the letters of
  `d.cuspidalWord` (the previous two items).
* `KPMultisegmentOrdering.mem_of_isKPWeakCuspidalSupport_of_isSubquotient_head`: if `P` is
  irreducible and `σ` is a subquotient of the normalized Jacquet module of `P` along `(b, t)` that
  is a metaplectic tensor product `(σ₁ ⊗ σ₂)_ω'` of irreducible representations, then `y` lies in
  every weak cuspidal support of `σ₂`. The proof is that of
  `mem_of_isKPWeakCuspidalSupport_of_isSubquotient`: a cuspidal refinement `S'` of `(b, t)` below
  `σ` (`exists_cuspidalRefinement_of_isSubquotient_kpNormalizedJacquet`) gives irreducible
  quasicuspidal `α` on `(b, t).flatten S'` and a nonzero morphism from the Jacquet module of `P`
  to a metaplectic tensor product of `α`; the classes of `α` form a weak cuspidal support of `P`,
  so by `isKPWeakCuspidalSupport_eq_of_isCosocleProduct` all blocks of `(b, t).flatten S'` have
  size `d₀`; by `getLast?_eq_of_kpNormalizedJacquet_hom_head` the last `α` has class `y`, and it
  lies in the second block; the entries of `α` in the second block give the weak cuspidal support
  of `σ₂` (`IsKPWeakCuspidalSupport.eq_of_size_eq`), which therefore contains `y`.
* `KPMultisegmentOrdering.kpJacquetTailAvoids_of_isCosocleProduct`: the main result above. The
  Jacquet part is the previous item. For the first part, a weak cuspidal support of `P` is the
  multiset of the letters of `d.cuspidalWord`, the concatenation of the increasing segment words
  (`cuspidalWord_eq_flatten`), which contains the class `y` of the first member of the first
  segment.

## Sources

* E. Kaplan, E. Lapid, J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
  (2023): Lemma 5.8 (printed p. 1071), whose tail hypothesis is `KPJacquetTailAvoids`; Theorem 7.5
  (printed p. 1084), the irreducibility and multiplicity one of the cosocle of
  `λ(𝔪)_ω = L(Δ₁) × ⋯ × L(Δ_k)`, proved as in Mínguez–Sécherre 2013.
* A. Mínguez, V. Sécherre, *Représentations banales de GL_m(D)*, Compositio Math. 149 (2013),
  §5.3 (printed p. 690): the grouping of the segments by their extremities and Lemme 5.6. This
  module supplies the tail hypothesis for one group of segment heads with a common initial
  extremity, in weak-class form.
