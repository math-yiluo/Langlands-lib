# Jacquet tails of products of segments with a common final member

Module `Langlands.Covering.KazhdanPatterson.KPSegmentGroupJacquetTail`.

## Setting

Kazhdan–Patterson covers of `GL_s(F)` given by the family of cocycles
`(K s).pointwiseMul (determinantTwist H c)` with local splitting data `D s`, genuine with respect
to the faithful character `ε` of `μ_n`. Let `d` be an ordering of a multisegment of rank `N * d₀`
(`KPMultisegmentOrdering`) whose segments `Δ₁, …, Δ_k` (`k = d.length`) all have cuspidal rank
`d₀ > 0`. For the last-factor and tail results, assume `N > 0`.
Since the degree of a segment is its length times its cuspidal rank, `N` is the total
number of members of the segments, the number of blocks of the uniform shape `(d₀, …, d₀)`; it is
not the number `k` of segments. Let `x` be a weak equivalence class (`KPWeakClass`), and assume
that every segment of `d` ends with a member of class `x`
(`KPMultisegmentOrdering.HasCommonLastClass d x`). Let `P` be the product `Z(Δ₁) × ⋯ × Z(Δ_k)` of
the socles of the segments along `d` for a central character `ω`
(`KPMultisegmentOrdering.IsSocleProduct`).

The hypothesis that all segments have cuspidal rank `d₀` is automatic for a group of segments
with `HasCommonLastClass d x`: a weak class records the cuspidal rank of its members as its first
component `x.1`, so all segments then have the cuspidal rank `x.1`.

The main result is the tail condition of Kaplan, Lapid and Zou, Lemma 5.8
(`KPJacquetTailAvoids`) for an irreducible such `P`:

> **`KPMultisegmentOrdering.kpJacquetTailAvoids_of_isSocleProduct`.** If `N > 0`, `P` is irreducible, and
> `x ∉ T`, then `KPJacquetTailAvoids P T`: no weak cuspidal support of `P` is contained in `T`,
> and for every composition `(b, t)` of `N * d₀` with positive parts and every subquotient `σ` of
> the normalized Jacquet module of `P` along `(b, t)` that is a metaplectic tensor product
> `(σ₁ ⊗ σ₂)_ω'` of irreducible representations, no weak cuspidal support of `σ₂` is contained
> in `T`.

Mínguez and Sécherre (*Représentations banales de GL_m(D)*, Compositio Math. 149 (2013), §5.3,
(5.3)–(5.4) and Lemma 5.6) group the segments of a multisegment by their final extremity and apply
their Proposition 2.1, the linear analogue of Kaplan, Lapid and Zou, Lemma 5.8, to the tensor
product of the group products. For the covers the groups are formed by the weak class of the
final member, and this module supplies the tail hypothesis of Lemma 5.8 for one group of segments
of a single cuspidal rank. The theorems about the ordering `d` (from
`KPMultisegmentOrdering.cuspidalJacquetWord_getLast?_eq` on) take as hypotheses the
Hilbert-pairing data used throughout the multisegment modules: `KPTensorFactorsFor`,
skew-symmetry and radical of `H`, the diagonal values of the cocycles, and comparison data `hmap`
with trivial cochains `hcochain`.

## Declarations

* `KPMultisegmentOrdering.HasCommonLastClass d x` (definition): for every segment `Δ` of `d`, the
  last member of `Δ`, at position `Δ.val.length - 1`, has weak class `x`
  (`KPCuspidalSegment.memberWeakClass`). This is the weak-class form of the grouping of the
  segments of a multisegment by their final extremity in Mínguez and Sécherre, §5.3, (5.3).
* `mem_last_of_getLast?_flatten_ofFn` (private): if the concatenation of words `L 0, …, L m` has
  last letter `x` and `L m` is nonempty, then `x ∈ L m`.
* `exists_second_block_of_getLast?_ofFn` (private): for a function `G` on the positions of the
  flattening of a refinement `S` of the two-block shape `(b, t)`, if `List.ofFn G` has last letter
  `x`, then `x = G (flattenBlockEquiv S ⟨1, j⟩)` for some position `j` of the second block. The
  proof splits the list block after block (`ofFn_comp_flattenBlockEquiv_symm`) and uses that the
  second block has a positive number of sub-blocks.
* `IsWordInterleaving.eq_nil_of_nil`, `IsWordInterleaving.getLast?_eq`: only the empty family
  interleaves to the empty word; if every word of an interleaving ends with `x`, then so does a
  nonempty interleaved word (induction on the interleaving).
* `SmoothRep.ne_zero_of_surjective_of_isIrreducible`,
  `SmoothRep.ne_zero_of_injective_of_isIrreducible`: a surjection onto, or an injection out of,
  an irreducible smooth representation is not the zero morphism.
* `exists_cuspidalRefinement_of_isSubquotient_kpNormalizedJacquet`: let `π` be an irreducible
  genuine representation of the cover of `GL_r(F)` and `τ` an irreducible genuine representation
  of the covered Levi of a block shape `B` which is a subquotient of the normalized Jacquet module
  `r_B(π)`. Then there are a refinement `S` of `B` and an irreducible quasicuspidal genuine `X` on
  the covered Levi of `B.flatten S` with a nonzero morphism `r_{B.flatten S}(π) → X` and a nonzero
  morphism from `τ` to the normalized induction of `X` from `B.flatten S` to `B`. Proof: in root
  coordinates, `τ` embeds into the induction of an irreducible cuspidal quotient `ρ` of a Jacquet
  module of `τ` (`exists_kpLeviCuspidalQuotient_and_embedding`); by transitivity of Jacquet
  modules `ρ` is a subquotient of `r_J(π)`, hence a quotient of it, since `r_J(π)` has finite
  length and `ρ` is cuspidal (`exists_surjective_of_isSubquotient_kpLevi`). The root subset `J`
  is the flattening of a refinement of `B` (`Aubert.exists_refinement_of_cuts_subset`), and `X` is
  `ρ` transported to the shape model; genuineness passes from `r_{B.flatten S}(π)` to its
  quotient `X`.
* `KPCuspidalSegment.weakWord_getLast?`: the word of a cuspidal segment ends with the class of its
  last member.
* `KPMultisegmentOrdering.cuspidalJacquetWord_getLast?_eq`: on the uniform shape `(d₀, …, d₀)`
  of positive total length `N`, if
  `r(P)` has a nonzero morphism to a metaplectic tensor product of irreducible quasicuspidal
  `π i`, then the last `π i` has class `x`. The word of the `π i` is an interleaving of the segment
  words (`KPMultisegmentOrdering.cuspidalJacquetWord_isWordInterleaving`), each of which ends with
  `x`.
* `KPMultisegmentOrdering.getLast?_eq_of_kpNormalizedJacquet_hom`: the same for any shape `C` of
  `N * d₀` with `N > 0` and all blocks of size `d₀` (such a shape is the uniform one).
* `KPMultisegmentOrdering.isKPWeakCuspidalSupport_eq_of_isSocleProduct`: for an ordering `d` of
  positive rank whose segments have cuspidal rank `d₀` and an irreducible `P`, every weak
  cuspidal support of `P` is the multiset of the classes of the members of the segments of `d`.
  Proof: `P` embeds into the induction of the metaplectic tensor product of the members
  (`exists_injective_kpLeviInduction_of_isSocleProduct`), whose blocks all have size `d₀`, and
  weak cuspidal supports are unique in that situation (`IsKPWeakCuspidalSupport.eq_of_size_eq`).
* `KPMultisegmentOrdering.mem_of_isKPWeakCuspidalSupport_of_isSubquotient`: for irreducible `P`
  and a subquotient `σ = (σ₁ ⊗ σ₂)_ω'` of `r_{(b,t)}(P)` with `σ₁`, `σ₂` irreducible, `x` belongs to
  every weak cuspidal support of `σ₂`. Proof:
  1. the cuspidal refinement above gives a refinement `S'` of `(b, t)`, an irreducible
     quasicuspidal `X` on `C = (b, t).flatten S'`, a nonzero `r_C(P) → X` and a nonzero morphism
     from `σ` to the induction of `X`;
  2. after changing the comparison data of `σ` (`isGenuineMetaplecticTensorProduct_iff_of_comparison`),
     `exists_kpNormalizedInduction_factorData_of_refinedCoveredInduction` writes `X` as a
     metaplectic tensor product of irreducible `α k` and embeds `σ₂` into the induction of an
     irreducible quasicuspidal metaplectic tensor product of the members of `α` in the second
     block;
  3. by Frobenius reciprocity `P` embeds into the induction of `X`, so the classes of the `α k`
     form a weak cuspidal support of `P`; by the previous theorem they are the classes of the
     members of `d`, so all blocks of `C` have size `d₀`;
  4. the `α k` are quasicuspidal (`isKPQuasicuspidal_factor_of_kpMetaplecticTensor`), so the last
     of them has class `x`, and that position lies in the second block;
  5. the weak cuspidal support of `σ₂` from step 2 has blocks of size `d₀`, so every weak cuspidal
     support of `σ₂` equals it (`IsKPWeakCuspidalSupport.eq_of_size_eq`) and contains `x`.
* `KPMultisegmentOrdering.kpJacquetTailAvoids_of_isSocleProduct`: the tail condition stated
  above. The first part holds because every weak cuspidal support of `P` is the cuspidal word of
  `d` (`KPMultisegmentOrdering.cuspidalWord_eq_flatten`), which contains the last member of the
  first segment, of class `x`; the second part is the previous theorem.

## Sources

* E. Kaplan, E. Lapid, J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Lemma 5.8 (the tail
  condition) and Theorem 7.5.
* A. Mínguez, V. Sécherre, *Représentations banales de GL_m(D)*, Compositio Math. 149 (2013),
  §5.3 (grouping the segments of a multisegment by their final members).
