# Ratios of frames through a tensor decomposition

Let `p : X → Z` be a morphism of schemes and `Θ : M ≅ N ⊗ L` an isomorphism of
modules on `Z`. Frames `ν : p^* N ≅ 𝒪_X` and `Ψ₂ : p^* L ≅ 𝒪_X` give a frame of
`p^* (N ⊗ L)` (`tensorPullbackTrivialization`), and through `Θ` a frame of `p^* M`.
`tensorFrameRatio preservation Θ p ν Ψ₁ Ψ₂` is the automorphism of `𝒪_X` that
compares a given frame `Ψ₁` of `p^* M` with it:
`Ψ₁⁻¹ ≫ p^* Θ ≫ tensorPullbackTrivialization p ν Ψ₂`. Here `preservation` is the
hypothesis that pullback commutes with tensor products, under which
`tensorPullbackTrivialization` is defined.

On a fibre over a point the ratio is a nonzero scalar. If `θ` multiplies by `λ`,
the lemmas below say that replacing `Ψ₁` by `Ψ₁ ≫ θ` divides the ratio by `λ`, and
replacing `ν` or `Ψ₂` by its composite with `θ` multiplies the ratio by `λ`.

## Results

- `structureAutPullback_frames`: evaluating two frames `F`, `G` of `p^* M` at a
  morphism `b : U → X` (`evaluateFrame`) and comparing the results gives the
  pullback along `b` of the automorphism `F⁻¹ ≫ G` (`structureAutPullback`).
- `evaluateFrame_mapIso`: evaluation commutes with precomposition by the pullback
  of an isomorphism of modules. This is the naturality of the composition
  comparison `compIso`.
- `evaluateFrame_tensorPullbackTrivialization`: evaluating the tensor frame of `ν`
  and `Ψ` gives the tensor frame of the evaluated frames. It follows from
  `tensorPullbackTrivialization_pullback_hom` and the compatibility of the
  composition comparison with tensor products (`compHom_tensor`).
- `tensorPullbackTrivialization_trans_left` and `_trans_right`: changing one of the
  two frames by an automorphism `θ` of `𝒪_X` composes the tensor frame with `θ`.
  This uses that the unitor `𝒪 ⊗ 𝒪 ≅ 𝒪` is multiplication (`tensorUnitMap_hom`).
- `tensorFrameRatio_pullback`: evaluating `ν`, `Ψ₁` and `Ψ₂` at `b` evaluates the
  ratio, so the pullback of the ratio along `b` is the ratio of the evaluated
  frames.
- `tensorFrameRatio_trans_first`, `tensorFrameRatio_trans_left` and
  `tensorFrameRatio_trans_right` give the effect of changing each of the three
  frames by an automorphism of `𝒪_X`.

## Provenance

These are formal consequences of the definitions of pullback frames, their
evaluation (`PullbackFrameEvaluation`) and the tensor trivializations of
`EqualCompositeTensor`. They are used in `ComplexAppellHumbertWeil` to compare the
fibres of `t^* L` and `N ⊗ L` at complex points. No source is followed.
