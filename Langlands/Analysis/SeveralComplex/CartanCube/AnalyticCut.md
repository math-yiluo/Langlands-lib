# Cousin and splitting properties of cuts of cubes

Module `Langlands.Analysis.SeveralComplex.CartanCube.AnalyticCut`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

The properties `CousinPair` and `SplitPair` and their image lemmas are stated for an arbitrary complex normed space `E`; the results on cuts of cubes in `σ → ℂ` assume the coordinate type `σ` finite (`[Fintype σ]`).

The quantitative results on a real cut of a cube (`exists_cousin_split`, `exists_mul_split`,
`exists_approx_slice`) restated for arbitrary open neighbourhoods, the form used to glue
generators and syzygies of coherent sheaves in Cartan's theory of cubes (H. Cartan, Séminaire
Cartan 1951/52, exposé XIX). `E`, `F` are complex normed spaces.

## Results

- `CousinPair X' X''` (**additive Cousin property** of two sets `X', X'' ⊆ E`): for every complex
  Banach space `V` (in `Type`), every open `W ⊇ X' ∩ X''` and every `f : E → V` complex
  differentiable on `W`, there are open `U' ⊇ X'`, `U'' ⊇ X''` with `U' ∩ U'' ⊆ W` and `f'`, `f''`
  complex differentiable on `U'`, `U''` with `f = f' - f''` on `U' ∩ U''`.
- `SplitPair X' X''` (**splitting property**): for every complex Banach algebra `𝔄` (in `Type`)
  with `‖1‖ = 1`, every open `W ⊇ X' ∩ X''` and all `A, B : E → 𝔄` complex differentiable on `W`,
  there are open `U' ⊇ X'`, `U'' ⊇ X''` with `U' ∩ U'' ⊆ W`, `B'` complex differentiable on `U''`,
  and `E'`, `E''` complex differentiable with invertible values on `U'`, `U''`, such that
  `1 + A z * (B' z - B z) = E' z * E'' z` for `z ∈ U' ∩ U''`.
- `CousinPair.image`, `SplitPair.image`: both properties pass to the images `L '' X'`, `L '' X''`
  under a continuous linear equivalence `L : E ≃L[ℂ] F`.
- `cousinPair_cut`, `splitPair_cut`: the two halves `(Q.cutLeft j t).toSet` and
  `(Q.cutRight j t).toSet` of a real cut of a cube have both properties.
- `rotI j : (σ → ℂ) ≃L[ℂ] (σ → ℂ)`, multiplication of the `j`-th coordinate by `i`
  (`rotI_apply`, `rotI_symm_apply`), with `image_rotI_cutLeft`, `image_rotI_cutRight`: the
  images under `rotI j` of the halves of the real cut of `Q.rot j` at level `t` are the halves
  `(Q.cutLow j t).toSet` and `(Q.cutHigh j t).toSet` of the imaginary cut of `Q`.
- `cousinPair_cutIm`, `splitPair_cutIm`: the two halves of an imaginary cut of a cube have both
  properties.

## Proofs

- `cousinPair_cut`: the two halves meet in the slice `S` (`toSet_cutLeft_inter_toSet_cutRight`);
  choose `S.thick δ ⊆ W` (`exists_thick_subset`), bound `f` on the compact set `S.cthick (δ/2)`,
  and apply `exists_cousin_split` with `δ/2` and `η = δ/4`. The sets `U'`, `U''` are the box
  thickenings by `δ/4` of the halves, which meet exactly in `S.thick (δ/4)`
  (`thick_cutLeft_inter_thick_cutRight`).
- `splitPair_cut`: choose `S.thick (2δ) ⊆ W`, a bound `M_A` of `A` on `S.cthick δ`, and the `ε` of
  `exists_mul_split` for `δ`. Runge approximation from the slice (`exists_approx_slice`) gives
  `B'` holomorphic on `Q.thick (2δ)` with `‖B' - B‖ ≤ ε / (M_A + 1)` on `S.cthick δ`, so
  `g = 1 + A (B' - B)` is holomorphic on `S.thick δ` with `‖g - 1‖ ≤ ε`; Cartan's splitting
  `g = E' E''` on `S.thick (δ/2)` finishes, with `U'`, `U''` the box thickenings by `δ/2` of the
  halves.
- Images: pull `W`, `f` (or `A`, `B`) back along `L`, apply the property, and transport the
  result: the new open sets are the images `L '' U'` and `L '' U''` (equivalently, the preimages
  under `L.symm`), and the new functions are the resulting functions composed with `L.symm`.
- Imaginary cuts: rewrite the halves as images under `rotI j` of the halves of a real cut of the
  rotated cube and use the image lemmas.
