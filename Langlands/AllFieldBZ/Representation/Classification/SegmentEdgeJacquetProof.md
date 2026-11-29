# Proof of the Jacquet filtration after an adjacent block merge

The module `Langlands.AllFieldBZ.Representation.Classification.SegmentEdgeJacquetProof`
proves

```
Langlands.AllFieldBZ.Classification.SegmentEdge.segmentEdgeJacquetFiltration :
  SegmentEdgeJacquetFiltration.{uF, uV, uW} F T
```

for every `F : Langlands.AllFieldBZ.LocalFieldPackage.{uF}` (an arbitrary
nonarchimedean local field) and every `T : F.TopologicalData`, with the three
universe parameters `uF` (the field), `uV` (the fine factors `σ_i`) and `uW`
(the coarse factors `Y_j`) left free. The statement is the one in
`SegmentEdgeJacquetStatement`; the theorem proves it unconditionally. It uses
the standard axioms `propext`, `Classical.choice` and `Quot.sound` only.

The filtration of the statement is a filtration of the actual normalized
`β`-Jacquet module
`(T.normalizedJacquetFunctor β).obj ((T.normalizedProductInductionFunctor γ).obj Y)`,
and its graded pieces are equivalent to the exact representations
`transport β β v hv (⊠ σ)`, where `v` runs over the minimal permutations
conjugating the Levi of `β` onto itself that are also minimal for `(γ, β)`.
The mathematics is the geometric lemma of Bernstein and Zelevinsky
(`bernstein-zelevinsky-1977-induced-i`, §2.12) applied as in Zelevinsky
(`zelevinsky-1980-induced-ii`, §1.6 and §2.8, step (4)), as recorded in the
Markdown of `SegmentEdgeJacquetStatement`.

## Notation

`B` is a block shape of rank `n` with `hk : k + 1 < B.length`,
`Γ = B.adjacentMerge k hk`, `S₀ = B.adjacentRefinement k hk` (the refinement of
`Γ` splitting its merged block back into blocks `k` and `k + 1` of `B`, and
leaving every other block whole) and `e = B.adjacentBlockEquiv k hk` (the
lexicographic bijection from pairs (block of `Γ`, inner block) to the blocks of
`B`). The two hypotheses of the statement are

- (H1) for every block `j` of `Γ` and every block shape `D` of size
  `Γ.size j` with `1 < D.length` and `D ≠ S₀ j`, the normalized Jacquet module
  `(T.normalizedJacquetFunctor D).obj (Y j)` is zero;
- (H2) for every `j`, the normalized Jacquet module of `Y j` along `S₀ j` is
  equivalent to `⊠_t σ (e ⟨j, t⟩)`.

All declarations of the module live in the namespace
`Langlands.AllFieldBZ.Classification.SegmentEdge`. The field-independent
block combinatorics and transport lemmas come from the modules
`Langlands.Representation.Classification.SegmentEdgeCombinatorics` and
`Langlands.Representation.Classification.SegmentEdgeJacquetReduction`
(namespace `Langlands.Classification.SegmentEdge`).

## Main results

- `segmentEdgeJacquetFiltration`: the statement, for every `F` and `T`. It
  applies `segmentEdgeJacquetFiltration_of_geometricLemma`, supplying the
  geometric lemma for `(Γ, β)` from
  `Langlands.AllFieldBZ.Geometric.padicGeometricLemma` at rank `m * r`; this
  rank is positive because `k + 1 < m` and `0 < r`.
- `segmentEdgeJacquetFiltration_of_geometricLemma`: the statement from
  `GeometricLemmaTheorem.{uF, uW} T Γ β` for every uniform shape
  `β = BlockShape.uniform m r hr` and every adjacent merge `Γ` of `β`. It
  applies `edgeFiltration_of_geometricLemma` with `uniform_size_lt` (every
  block of `β` has size `r < r + r`).
- `edgeFiltration_of_geometricLemma`: for a general shape `B` satisfying
  `hsize : ∀ c c' d, c ≠ c' → B.size d < B.size c + B.size c'` and given
  `GeometricLemmaTheorem.{uF, uW} T Γ B`, the conclusion of the statement holds
  with `B` in place of the uniform shape, for families `σ` (universe `uV`) and
  `Y` (universe `uW`) satisfying (H1) and (H2).

## Proof of `edgeFiltration_of_geometricLemma`

1. **The actual geometric filtration.** The geometric lemma gives refinements
   `S w` of `Γ` and `R w` of `B` with the intersection equalities, an
   enumeration `enum : Fin m ≃ MinimalRepresentatives Γ B` and a natural
   filtration of the functor `jacquetInductionFunctor T Γ B` (normalized
   induction from `Γ` followed by the normalized `B`-Jacquet functor) whose
   graded functors are isomorphic to the geometric pieces
   `geometricPieceFunctor T Γ B w (S w) (R w) _ _`. Evaluating the filtration at
   `ρ_Y = FiniteTensor.externalSmoothObject Y` (`objectFiltrationAt`) gives a
   filtration of the target Jacquet module itself, since
   `T.normalizedProductInductionFunctor Γ` applied to `Y` is by definition the
   normalized induction of `ρ_Y`. Each graded quotient is equivalent to the
   evaluated piece by `Representation.equivOfIso` of the natural isomorphism.

2. **Proper Jacquet vanishing removes the other grades.** Call an index `i`
   retained when `ConjugatesLevi B B (enum i)`. Let `i` be not retained and
   `w = enum i`. By `exists_bad_block_of_not_conjugatesLevi` (which uses
   `hsize`), some block `j` of `Γ` has source refinement `S w j` with at least
   two blocks and different from `S₀ j`. Hypothesis (H1) makes the normalized
   Jacquet module of `Y j` along `S w j` zero. The refined Jacquet tensor
   formula, the published
   `Langlands.RefinedJacquetTensor.localFieldRefinedJacquetTensor`, identifies
   the normalized refined Jacquet module of `⊠_j Y_j` along `S w` with the
   external tensor `⊠_j` of the normalized factor Jacquet modules along
   `S w j`; an indexed tensor product with one zero factor is zero
   (`piTensorProduct_subsingleton`), so this refined Jacquet module is zero
   (`refinedJacquet_external_subsingleton`). Every later step of the geometric
   piece (the two equality relabelings, the intersection transport, which keeps
   the carrier, and the normalized refined induction) preserves zero carriers
   (`subgroupEqualityFunctor_subsingleton`,
   `normalizedRefinedInductionFunctor_subsingleton`), so the whole piece is
   zero (`geometricPiece_subsingleton`). Hence the `i`-th graded quotient of the
   evaluated filtration is zero.

3. **Deleting the zero grades.** The published
   `ObjectRepFiltration.zeroFactorDeletionTheorem` gives a filtration `t` of the
   same Jacquet module with `N` steps and a bijection from `Fin N` to the
   retained indices, the `j`-th graded quotient of `t` being equivalent to the
   graded quotient of the retained index. The retained indices are carried by
   `enum` to the minimal `(Γ, B)` representatives conjugating the Levi of `B`
   onto itself, and by `retainedEquiv` to
   `{v : MinimalConjugatingPermutations B B // IsMinimalRepresentative Γ B v}`;
   both bijections keep the underlying permutation.

4. **The retained grades.** For a retained `w`,
   `eq_adjacentRefinement_of_conjugatesLevi` gives `S w = S₀`, and
   `geometricPiece_equiv_of_conjugates` identifies the piece with
   `transport B B w hw (⊠ σ)`. Composing the three equivalences (from the
   deletion, from the natural isomorphism and from this identification) gives
   the required graded-piece equivalence.

## The retained pieces: `geometricPiece_equiv_of_conjugates`

For `w` with `hw : ConjugatesLevi B B w`, source refinement `S₀` and any target
refinement `R`, the piece `(geometricPieceFunctor T Γ B w S₀ R hS hR).obj ρ_Y`
is equivalent to `transport B B w hw (⊠ σ)`, assuming (H2). The steps follow the
definition of the piece (inner Jacquet, relabel, transport, relabel, inner
induction):

- `mergedJacquetEquiv`: the normalized refined Jacquet module of `⊠_j Y_j`
  along `S₀` is equivalent to `(⊠_i σ_i) ∘ refinedToLevi B k hk`. It composes
  the refined Jacquet tensor formula
  `RefinedJacquetTensor.localFieldRefinedJacquetTensor`, the external tensor
  product of the (H2) equivalences (`FiniteTensorFiltration.externalCongr`),
  and the inverse of `FiniteTensor.regroupEquiv` along `e`, all pulled back
  along the inverse of `refinedLeviEquiv` (`FiniteTensorFiltration.compCongr`).
- `subgroupEqualityCompEquiv` carries this equivalence across the relabeling
  `refinedLevi = sourceLevi`; `leviEmbedding_refinedToLevi` shows that the
  resulting homomorphism to the Levi of `B` preserves the ambient matrix.
- `intersectionTransportEquivOf` identifies the intersection transport with
  `transport B B w hw (⊠ σ)` restricted to the target intersection.
- `sourceLevi_merge_eq_top`: the target intersection `sourceLevi F B Γ w⁻¹` is
  the whole Levi of `B`, so `refinedLevi F B R = ⊤`. After the relabeling
  `subgroupEqualityEquiv`, the published all-field
  `Langlands.AllFieldBZ.CuspidalSupport.fullRefinedInductionEquiv` identifies
  the full normalized refined induction with `transport B B w hw (⊠ σ)`, which is
  smooth by `isSmooth_transport`.

## Technical options

The module sets `backward.isDefEq.respectTransparency.types false`, as do the
published `SegmentEdgeJacquetReduction` and
`AssociatedGeometricPiecesEquivalenceProof`. The theorems
`geometricPiece_equiv_of_conjugates` and `edgeFiltration_of_geometricLemma` use
`maxHeartbeats 1600000`; they exceed the default limit.

## Relation to the p-adic module

The module `Langlands.Representation.Classification.SegmentEdgeJacquetReduction`
contains the same argument over the p-adic field package
`Langlands.PadicField p`, for the statement
`Langlands.Classification.SegmentEdgeJacquetFiltration`, from an assumed
geometric lemma. The present module repeats its field-dependent part
(`refinedJacquet_external_subsingleton`, `geometricPiece_subsingleton`,
`mergedJacquetEquiv`, `geometricPiece_equiv_of_conjugates` and the assembly)
over `Langlands.AllFieldBZ.LocalFieldPackage`, with the all-field geometric
pieces and the all-field refined induction lemmas, and supplies the geometric
lemma from `Langlands.AllFieldBZ.Geometric.padicGeometricLemma`.
