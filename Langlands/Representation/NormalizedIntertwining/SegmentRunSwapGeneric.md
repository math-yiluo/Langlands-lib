# The swap move for abstract refined data

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunSwapGeneric`.

The exchange of two items in the surjectivity argument of MW §I.8, Lemma (ii), stated for an
abstract coarse datum `B` refined by `S`, with item images `J` (module `RefinedLocalImage`), a
coarse permutation `σ` and a transport of the flattened data to a permuted segment datum. The
statement is generic so that applications only instantiate it.

## Declarations

- `refinedParameter_comp_affine`: the refined parameter of an affine family of outer
  parameters is affine.
- `permutedShape_heq_of_heq`, `permutedBlocks_heq_of_heq`, `permutedParameter_heq_of_heq`,
  `permutedParameterFun_heq_of_heq`: permuted data along equal data.
- `srcEmbChart`, `compactRestriction_srcEmb`, `srcEmb_injective`: the refined embedding
  `refinementSourceEquiv ∘ Ind ι` of the induced item images, its compact-chart map and its
  injectivity.
- `tgtEmbChart`, `compactRestriction_tgtEmb`: the same for the target embedding
  `refinementTargetEquiv ∘ Ind (ι ∘ σ⁻¹)`.
- `swap_hmove_generic`: the cleared identity relating the restricted presentation of the
  refined exchange, a presentation `Q` of `N(σ, J, ·)` and the two embeddings, along an affine
  map `μ` of coarse parameters. It is `refinedSubblock_cleared_eq_of_full` (module
  `SegmentRunSwapMove`) pulled back along `μ`.
- `swap_hcoc_generic`: the cocycle identity for presentations transported to an equal
  intermediate datum (`cleared_comp_heq`, `exists_restrictedPresentation_heq`).
- `RationalFamily.heq_value`: values of heterogeneously equal families.
- `swapMove_generic`: if the numerators of the restricted presentation of `N(y, π₀)` take
  values in the image of the refined embedding of the item images, and its value at `t₀` maps
  onto that image, then the same holds for `N(τ y, π₀)` and the target embedding of the
  exchanged item images. The hypotheses are a presentation of the refined exchange regular at
  some point, the pair-polynomial factorization (`HasRefinedPairPolynomials`), a presentation
  `Q` of `N(σ, J, ·)` regular at the item centres with surjective value, and a restricted
  presentation of `N(τ y, π₀)` regular at `t₀`. The proof transports the presentations to
  the permuted segment datum and applies `embeddedImage_transfer` (module `EmbeddedImageTransfer`) with `M = Q`, the
  identity `swap_hmove_generic` and the cocycle identity `swap_hcoc_generic`.
