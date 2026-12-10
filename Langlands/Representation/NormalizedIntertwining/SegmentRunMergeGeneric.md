# The merge move for abstract refined data

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunMergeGeneric`.

Two block-diagonal reversals on a common source datum, the second the composite of the first
with a permutation `ρ` of the target of the first, give a move on the items invariant: if the
numerators of the presentation of `N(y, π₀)` take values in the image of the first reversal
(and its value at `t₀` maps onto it), the same holds for `N(τ y, π₀)` and the image of the
second reversal. This is the merge of a member into the item next to it in MW §I.8, Lemma (ii).

## Declarations

- `RationalFamily.num_eq_of_heq`: a factorization `num = den • E ∘ D` transports to
  heterogeneously equal families, with the casts of the source and target data.
- `mergeMove_generic`: the merge move. The inputs are:
  - the cocycle relation and irreducible admissible blocks `π₀`, `δ₁ g j`, `δ₂ g j`;
  - restricted presentations `X` of `N(y, π₀)` and `Z` of `N(τ y, π₀)` along `θ`, both regular
    at `t₀`;
  - for `i = 1, 2`: normalized presentations `Qᵢ g` of the item reversals `σᵢ g`, regular at the
    offsets `vᵢ g`; an affine map `μᵢ(t) = cᵢ + nᵢ t` from `ℂ^κ` with integer coefficients `nᵢ`;
    a full normalized presentation `Pᵢ` of the block-diagonal reversal
    `wᵢ = blockDiagonalPermutation Cᵢ Sᵢ σᵢ` of the flattened datum; and a supplied parameter
    `sᵢ ∈ ℂ^κ` such that `Pᵢ` is regular at the refined image
    `refinedParameter Cᵢ Sᵢ vᵢ (μᵢ sᵢ)` of `sᵢ` under its own affine map `μᵢ`. These regular
    points are the witnesses used to form the two affine restrictions of `P₁` and `P₂` along
    `t ↦ refinedParameter Cᵢ Sᵢ vᵢ (μᵢ t)`;
  - the identification of the two flattened data and of their refined parameters (`hBa`, `hπa`,
    `hθa`) and `hw : w₂ = ρ w₁`;
  - a restricted presentation `Y` of `N(ρ, ·)` on the target of the first reversal along its
    permuted refined parameter, with that target, parameter and `ρ` identified with
    `y π₀`, `t ↦ y θ(t)` and `τ` (`hB`, `hπ`, `hθf`, `hρ`);
  - the numerators of `X` take values in the image of the first reversal (`hrange`), and the
    image of `X.value(t₀)` contains it (`hinv`).

  The affine restrictions of `P₁`, `P₂` factor through the induced item images
  (`blockDiagonal_affineRestrict_num`, module `SegmentRunMergeFactor`). The restricted cocycle relation
  (`restrictedCocycle`) gives the cleared composition of `Y` and the restriction of `P₁` with the
  restriction of `P₂`. Then `exists_family_of_factorizations` (module `EmbeddedImageFactorization`) gives a family `M` on the
  item images, regular everywhere with surjective values, with `den_Y · E₂ ∘ M = Y ∘ E₁`, and the
  proof concludes with `move_generic` (module `SegmentRunMoveGeneric`).
