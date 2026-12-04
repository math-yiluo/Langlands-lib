# Block families on an adjacent merge of the uniform shape

Let \(B_I\) be the uniform shape `BlockShape.uniform m d hd` and \(p + 1 < m\). The coarse shape \(B_c\) is `BlockShape.adjacentMerge B_I p hp`: blocks \(p\) and \(p+1\) are merged into one block of size \(2d\). The refinement \(S_c\) is `BlockShape.adjacentRefinement B_I p hp` (module `Langlands.Group.GL.AdjacentMergeShape`). This module defines the block families that make a coarse metaplectic tensor product on \(B_c\) with a representation \(\delta\) of the cover of rank \(2d\) in the merged block. It also proves the inner tensor hypothesis of the refined-cover results (`exists_refinedCoveredInduction_tensor_embedding`, module `RefinedCoveredTensorQuotient`) for these families. The covers are `(K s).pointwiseMul (determinantTwist H c)`, with local splittings `D s`, and `KPFamilyRep K H c ε D s` is the type of genuine smooth representations of the cover of rank \(s\).

## Shapes

- `adjacentMerge_uniform_size_merged`, `adjacentMerge_uniform_size_single`: the merged block has size \(2d\) and every other block has size \(d\).
- `adjacentRefinement_length_pos`: every block of \(S_c\) is nonempty.
- `adjacentLabel i`: the original block at the first position of block \(i\) of \(B_c\). `adjacentLabel_val`: its index is \(i\), or \(i + 1\) after the merged slot.
- `adjacent_flatten_length`, `adjacent_flatten_eq_uniform`: flattening \(S_c\) gives back \(B_I\).
- `adjacentRefinement_eq_oneBlockShape`: away from the merged slot, the block of \(S_c\) is the one-block shape `CuspidalSupport.LeviAdmissibility.oneBlock` (module `KPOneBlockMetaplecticTensor`).
- `heq_adjacentRefinement_merged`: at the merged slot, the block of \(S_c\) is heterogeneously equal to `BlockShape.uniform 2 d hd`, through `BlockShape.rankCast`.

## Families

- `rankCastRep h π`: transport of a genuine representation along an equality of ranks `h : s = t`. `heq_rankCastRep`, `rankCastRep_isIrreducible` and `exists_centralCharacter_rankCastRep` say that it is heterogeneously equal to \(\pi\) and keeps irreducibility and the existence of a central character.
- `adjacentCoarseFamily lam δ`: the family on \(B_c\). It is \(\delta\) in the merged block and `lam (adjacentLabel i)` in block \(i\) otherwise, each transported to the rank of its block.
- `adjacentFineFamily lam`: the family `lam` on the flattened refinement, numbered as \(B_I\). Its ranks are definitionally \(d\).
- `heq_nestedRankRep`: the nested reading `nestedRankRep` of a flattened family (module `RefinedBlockPowerTensor`) is heterogeneously equal to the family itself.
- `cast_flattenBlockEquiv_adjacent`: the flattened numbering of \(S_c\) is the label bijection `adjacentBlockEquiv`.
- `heq_adjacentCoarseFamily_merged`, `heq_nested_adjacent_single`, `heq_nested_adjacent_merged`: at the merged slot the coarse factor is \(\delta\) and the nested fine factors are `lam ⟨p⟩, lam ⟨p+1⟩`. Elsewhere the nested family is the one-entry family of the coarse factor.

## Inner tensors

- `exists_isGenuineMetaplecticTensorProduct_of_heq_uniformTwo`: a metaplectic tensor product on `BlockShape.uniform 2 d hd`, for a comparison `mB`, transfers to any shape, family and representation heterogeneously equal to the given ones, for any comparison: the statement gives a metaplectic tensor product for some central character of the cover of the transported rank. The proof substitutes the equalities, takes the given central character, and changes the comparison by `isGenuineMetaplecticTensorProduct_iff_of_comparison`.
- `exists_adjacent_inner_tensor`: assume each `lam k` is irreducible with a central character. Assume the normalized Jacquet module of \(\delta\) along `BlockShape.uniform 2 d hd` is a metaplectic tensor product of `lam ⟨p⟩, lam ⟨p+1⟩`. Let the comparisons `mᵢ i` have trivial cochain. Then for every block \(i\) of \(B_c\), the normalized Jacquet module of the coarse factor along \(S_c\,i\) is a metaplectic tensor product of the nested fine factors for some central character. The merged block uses the previous transfer. The other blocks use `isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape`.
