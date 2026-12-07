# Opposite compositions through block refinement

Let `B` be a block shape with refinement `S`, so that each coarse block
`π_i` is identified (by an isomorphism `e_i`) with the normalized induction of
the refined blocks `δ_{i,j}` twisted by real exponents `v_{i,j}`. Let `σ` and
`ρ` be permutations of the coarse blocks with `ρσ = 1`. The main theorem,
`smul_comp_eq_inducedIdentity_of_refined`, compares the composite of the two
opposite coarse unnormalized intertwining operators for `σ` and `ρ` with the
composite of the refined operators. If `c` times the refined composite is the
identity at the refined parameter of `s`, then `c` times the coarse composite
is the identity at `s`.

The comparison uses the Library's refinement framework:
`refinementPullback` (`RefinementPresentationPullback`) turns a presentation
of the refined unnormalized operator into one of the coarse operator, and
`refinementSourceEquiv` and `refinementTargetEquiv` identify the coarse
inductions with refined inductions.

## Combinatorics of the permuted refinement

Permuting the coarse blocks by `σ` and refining by the permuted refinement
`permutedRefinement B S σ` gives the flattened shape of `B` permuted by the
refined permutation `τ = refinedPermutation B S σ`. This equality of shapes
is `permutedShape_flatten`.

- `shapeCastPermutation_apply` and `shapeCastParameter_apply` describe the
  transport of a permutation and of a parameter function along an equality of
  block shapes.
- `finSigmaFinEquiv_val_comp`: the numbering of a flattened list depends only
  on the lengths of the inner lists.
- `refinedFlatten_length` and `refinedFlatten_index_match` match the inner
  blocks of the permuted refinement with those of the original refinement.
- `refinedFlatten_permutation_mul`: if `ρσ = 1`, then the refinement of `ρ` on
  the permuted shape, moved along `permutedShape_flatten`, inverts `τ`.
  `refinedOppositePermutation B S σ ρ` is that moved permutation, and
  `refinedOppositePermutation_mul` states `refinedOppositePermutation B S σ ρ * τ = 1`.

## Transport along the shape equality

- `castBlocks_eq_of_heq`, `blockTensorShapeCast` and
  `blockTensorShapeCast_tprod` transport block tensors along an equality of
  shapes and inducing blocks; on pure tensors the transport acts factor by
  factor.
- `exists_unnormalizedPresentation_shapeCast` transports an unnormalized
  presentation along such an equality, together with the permutation. The
  transported presentation is regular at a parameter exactly when the
  original one is regular at the transported parameter. On compact
  restrictions, source coefficients are transported by
  `blockTensorShapeCast`, and target coefficients by the same transport
  conjugated by the two tensor reindexings.
- `refinedFlatten_family_eq`, `refinedFlatten_parameter_eq` and
  `refinedFlatten_coefficient_reindex` identify the flattened permuted blocks,
  the refined permuted parameter, and the refined coefficients of the permuted
  blocks with the permutations by `τ` of the original refined data.

## Identity operators and reindexing

- `smul_eq_of_transport` is a linear-algebra lemma: if `R (Ψ (A⁻¹ a)) = q`
  and `c q = R (Ψ b)`, then `c a = A b`.
- `tensorReindex_reindex`: reindexing block tensors by `σ` and then by `ρ` is
  reindexing by `ρσ`.
- `compactRestriction_inducedIdentity`: the compact restriction of the
  identity operator `inducedIdentity π s h` (with `h : σ = 1`) reindexes the
  block tensor by `σ`. `compactRestriction_inducedIdentity_mul` gives, for
  `h : ρσ = 1`, the reindexing by `σ` followed by `ρ`.
- `smul_compactRestriction_comp_of_eq_inducedIdentity`: if `c • C.comp A` is
  the identity operator for `ρσ = 1`, then on compact restrictions `c C(A y)`
  reindexes the block tensor of `y` by `σ` and then by `ρ`. This turns an
  operator identity at the refined level into the hypothesis `hfine` of the
  main theorem.

## The pointwise composite

`smul_refinementPullback_apply_eq` is the core computation. Its inputs are a
refined presentation `P₁` for `τ`, a refined presentation `Q` for the moved
refinement of `ρ`, and a presentation `P₂` of the refinement of `ρ` on the
permuted flattened blocks whose compact restrictions match those of `Q`
through the shape transport (`htv`, the form produced by
`exists_unnormalizedPresentation_shapeCast`). Suppose that, for every refined
vector `y`, `c` times the compact restriction of `Q(x') P₁(x) y` is the
reindexing of the compact restriction of `y` by `τ` and then by the moved
refinement of `ρ` (`hfine`). Here `x` is the refined parameter of `s` and
`x'` its permutation by `τ`. If `f₂` restricts to the reindexing of `f` by
`σ` and then `ρ`, then `c` times the pullback of `P₂`, applied to the pullback
of `P₁` applied to `f`, equals `f₂`.

The proof first rewrites the pullback of `P₁` at `f` through the target
equivalence (`refinementPullback_value_apply`). It then compares compact
restrictions. `compactRestriction_refinementSourceEquiv` and
`compactRestriction_refinementTargetEquiv` express them by the coefficient
evaluations. `refinedFlatten_coefficient_reindex` and
`refinementTargetCoefficientEval_reindex` move the coefficient evaluation of
the permuted blocks across the shape transport. `smul_eq_of_transport` then
cancels the transport and the reindexing in `htv` against `hfine`. Finally,
`refinementPullback_value_apply` for `P₂` and the target equivalence for the
refinement of `ρ` return to the coarse induction.

## The main theorem

`smul_comp_eq_inducedIdentity_of_refined` takes coarse unnormalized
presentations `M₁` for `σ` and `M₂` for `ρ`, refined unnormalized
presentations `P₁` for `τ` and `Q` for the moved refinement of `ρ`, all for
the same Haar measure, regular at the points where they are evaluated, and
the refined relation `hfine` at the refined parameter of `s`. For admissible
blocks it concludes `c • (M₂.value (σ s)).comp (M₁.value s) = inducedIdentity π s h`.

Proof: `exists_unnormalizedPresentation_shapeCast` transports `Q` to a
presentation `P₂` of the refinement of `ρ` on the permuted flattened blocks.
`isUnnormalizedPresentation_refinementPullback` shows that the pullbacks of
`P₁` and `P₂` are unnormalized presentations of the coarse operators; by
`unnormalizedPresentation_cross_eq` and `RationalFamily.value_eq_of_cross_eq`
their values agree with those of `M₁` and `M₂` at the regular points. The
operator identity is checked pointwise (`DFunLike.ext`), and
`smul_refinementPullback_apply_eq` with `f₂ = inducedIdentity π s h y` and
`compactRestriction_inducedIdentity_mul` finishes the proof.

## Mathematical origin

The comparison is the compatibility of intertwining operators with induction
in stages: an operator induced from a Levi subgroup of a parabolic subgroup
agrees, under transitivity of induction, with the operator for the refined
permutation of the inner blocks. Its role here is the reduction of the
gamma composition for a pair of blocks to the corresponding composition for
the essentially square-integrable blocks of their standard modules, as
described in `CocycleGammaSquareIntegrable`.
