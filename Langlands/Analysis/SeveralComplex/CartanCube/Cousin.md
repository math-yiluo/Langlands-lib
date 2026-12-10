# The additive Cousin problem for a real cut of a cube, with bounds

Module `Langlands.Analysis.SeveralComplex.CartanCube.Cousin`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

Throughout, the coordinate type `σ` is finite (`[Fintype σ]`), except in the elementary lemmas that do not need it.

Let `Q : Cube σ` be cut in the coordinate `j` along `re z_j = t`, with
`(Q.lo j).re ≤ t ≤ (Q.hi j).re`, into `X' = Q.cutLeft j t`, `X'' = Q.cutRight j t` and the slice
`S = Q.slice j t` (module `Cube`). `V` is a complex Banach space.

## Results

- `exists_cousin_split` (**additive Cousin problem with bounds**). Let `0 < η < δ`, let
  `f : (σ → ℂ) → V` be complex differentiable on `S.thick δ` with `‖f z‖ ≤ M` there, and put
  `ℓ = (Q.hi j).im - (Q.lo j).im`. Then there are `f', f''` with `f'` complex differentiable on
  `X'.thick (δ - η)`, `f''` complex differentiable on `X''.thick (δ - η)`, `f = f' - f''` on
  `S.thick (δ - η)`, and `‖f'‖ ≤ (4δ + ℓ) M / η` on `X'.thick (δ - η)`,
  `‖f''‖ ≤ (4δ + ℓ) M / η` on `X''.thick (δ - η)`.
- Auxiliary: `cauchyIntegrand f z ζ = (ζ - z_j)⁻¹ • f (Function.update z j ζ)`;
  `differentiableOn_segmentIntegral` (an interval integral of `cauchyIntegrand` along a
  continuous path is holomorphic in `z` on an open set as long as the inserted points stay in the
  domain of holomorphy of `f` and the path avoids `z_j`); `rightPart`, `leftPart` (the parts of
  the boundary integral of a rectangle `[x₀, x₁] × [y₀, y₁]` to the right and to the left of the
  line `re = t`) with `rectIntegral_eq_leftPart_add_rightPart`; the elementary bounds
  `norm_inv_sub_le` and `norm_intervalIntegral_le_of_le`.

## Proofs

The classical construction (H. Cartan, Séminaire Cartan 1951/52, exposé XIX; for the bounded
Cauchy-contour split, Gunning–Rossi, *Analytic functions of several complex variables*,
§VI.E, Lemma 6, p. 198). Put `δ₁ = δ - η/2` and let `R`
be the rectangle `[t - δ₁, t + δ₁] × [(Q.lo j).im - δ₁, (Q.hi j).im + δ₁]`. For
`z ∈ S.thick (δ - η)`, the coordinate `z_j` lies in the interior of `R` and every point
`Function.update z j ζ` with `ζ ∈ R` lies in `S.thick δ`, so the Cauchy integral formula on a
rectangle (`rectIntegral_smul_inv_sub`) writes `2πi f z` as the boundary integral of
`cauchyIntegrand f z`. Splitting the boundary at the line `re = t` gives `f = f' - f''` with
`f' = (2πi)⁻¹ ·` (integral over the right part) and `f'' = -(2πi)⁻¹ ·` (integral over the left
part). Each contour integral is holomorphic on an open parameter domain on which replacing
`z_j` by the points of that part of the contour stays in `S.thick δ` (where `f` is holomorphic)
and `z_j` avoids that part of the contour (`differentiableOn_segmentIntegral`). Both hold for the
right part on `X'.thick (δ - η)`: the coordinates other than `j` stay within `δ - η < δ` of those
of `Q`, the contour points lie within `δ₁ < δ` of the slice's `j`-th rectangle, and the right part
of the boundary stays at distance at least `η/2` from `z_j`. So `f'` is holomorphic there. The right part consists of two horizontal sides of
length `δ₁` and one vertical side of length `ℓ + 2δ₁`; on it the kernel satisfies
`‖(ζ - z_j)⁻¹‖ ≤ (η/2)⁻¹` (`norm_inv_sub_le`), so
`‖f'‖ ≤ (2π)⁻¹ (η/2)⁻¹ M (4δ₁ + ℓ) = π⁻¹ (4δ₁ + ℓ) M / η ≤ (4δ + ℓ) M / η`. The same argument
applies to `f''` on `X''.thick (δ - η)`.
