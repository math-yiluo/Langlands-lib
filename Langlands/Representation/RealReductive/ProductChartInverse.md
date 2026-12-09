# Exponential coordinates through products of one-parameter subgroups

Module: `Langlands.Representation.RealReductive.ProductChartInverse`.

For a basis `Y₀, …, Y_{N-1}` of the Lie algebra `𝔤` of a linear real reductive group
`R : RealReductiveGroup 𝔸 G`, the exponential coordinates `z ↦ exp (∑ᵢ zᵢ Yᵢ)` near `0` factor
through the coordinates of the second kind `s ↦ exp (s₀ Y₀) ⋯ exp (s_{N-1} Y_{N-1})`
(`R.productChart Y`, module `ProductExpChart`) by a real analytic change of variables.

## Main results

- `exists_analyticAt_localInverse`: a map `Φ : E → E` of a real Banach space that is analytic at
  `0`, fixes `0` and has derivative the identity at `0` has a map `ψ`, analytic at `0` with
  `ψ 0 = 0`, such that `Φ (ψ y) = y` for `y` near `0`. The map `ψ` is the local inverse
  `HasStrictFDerivAt.localInverse` of the inverse function theorem; its analyticity is Mathlib's
  analytic inverse function theorem `OpenPartialHomeomorph.analyticAt_symm'`.
- `Langlands.LinearLieGroup.analyticAt_expSymm_one`: the local logarithm
  `(expPartialHomeomorph 𝔸).symm` is real analytic at `1` (same theorem, applied to the
  exponential series, whose derivative at `0` is the identity).
- `Langlands.LinearLieGroup.analyticAt_prodExpVal`: the ordered product `t ↦ ∏ᵢ exp (tᵢ Xᵢ)` in a
  complete normed algebra is real analytic (`analyticAt_list_prod`, `NormedSpace.exp_analytic`).
- `Langlands.LinearLieGroup.analyticAt_prodExpCoord_zero`: the transition map
  `Langlands.LinearLieGroup.prodExpCoord b`, `t ↦` the coordinates in the basis `b` of the
  projection to `𝔤` of `log (∏ᵢ exp (tᵢ bᵢ))`, is real analytic at `0`.
- `RealReductiveGroup.coe_toUnits_productChart`: the image of `R.productChart Y s` in `𝔸` is
  `prodExpVal (fun i => Yᵢ) s`.
- `RealReductiveGroup.exists_analyticAt_productChart_inverse`: there is
  `ψ : ℝ^N → ℝ^N`, real analytic at `0` with `ψ 0 = 0`, such that
  `exp (∑ᵢ zᵢ Yᵢ) = R.productChart Y (ψ z)` for all `z` near `0`.

## Proof of the last result

The norms on `𝔸` are those of `moduleNormedRing`. Let `Φ = prodExpCoord Y`; it is analytic at
`0`, fixes `0` (`prodExpCoord_zero`), and has derivative the identity at `0`
(`hasFDerivAt_prodExpCoord_zero`, module `Langlands.Geometry.Manifold.LinearLieGroup.ProductCoordinates`).
Let `ψ` be the analytic local right inverse of `exists_analyticAt_localInverse`. For `z` near `0`,
`g = ∏ᵢ exp (ψ(z)ᵢ Yᵢ)` lies in the neighbourhood `nhdOne` of `1` of the closed-subgroup structure
`R.isExpLieAlgebra`, so `log g ∈ 𝔤` (`IsExpLieAlgebra.symm_mem_lie`, as `g` is the image of the
element `R.productChart Y (ψ z)` of `G`). The projection to `𝔤` then fixes `log g`, and
`Φ (ψ z) = z` says that `log g = ∑ᵢ zᵢ Yᵢ`. Hence `exp (∑ᵢ zᵢ Yᵢ) = exp (log g) = g`
(`IsExpLieAlgebra.exp_symm`), and the two elements of `G` agree because `R.toUnits` is injective.
