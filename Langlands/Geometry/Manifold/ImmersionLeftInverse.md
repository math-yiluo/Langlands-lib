# Local left inverses of analytic immersions

`exists_contMDiffAt_leftInverse_of_mfderiv_injective` is the local form of the immersion theorem
used to compare two analytic structures on one embedded set. Let `𝕜` be `ℝ` or `ℂ` (any
`RCLike` field), let `M` and `N` be analytic manifolds without boundary modelled on
finite-dimensional normed spaces `E` and `F` (model with corners `𝓘(𝕜, E)` and `𝓘(𝕜, F)`), and
let `f : M → N` be analytic (`ContMDiffAt` of order `ω`) at `x` with injective manifold
derivative `mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f x`. Then there is a map `g : N → M`, analytic at `f x`,
with `g (f y) = y` for every `y` in a neighborhood of `x`. Only `M` needs the analytic manifold
structure; the chart of `N` at `f x` enters only through `extChartAt`.

## Proof

Write `e` and `e'` for the extended charts of `M` at `x` and of `N` at `f x`, and `φ = e' ∘ f ∘
e.symm` for `f` written in these charts (`writtenInExtChartAt`). Since the models have no
boundary, `contMDiffAt_iff` makes `φ` analytic at `e x` in the usual sense, and
`MDifferentiableAt.mfderiv` identifies the manifold derivative of `f` at `x` with
`A = fderiv 𝕜 φ (e x)`, up to the identity casts `tangentSpaceCastModel`. So `A` is injective.
Since `E` is finite-dimensional, `A` has a continuous linear left inverse `L`
(`ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional`).

The map `L ∘ φ : E → E` is analytic at `e x` with derivative `L ∘ A`, the identity. The analytic
inverse function theorem (`ContDiffAt.localInverse`, `ContDiffAt.to_localInverse`) gives a local
inverse `h`, analytic at `L (φ (e x)) = L (e' (f x))`, with `h (L (φ z)) = z` for `z` near `e x`
(`HasStrictFDerivAt.eventually_left_inverse`). The left inverse is `g = e.symm ∘ h ∘ L ∘ e'`. It
is analytic at `f x` as a composite of the chart `e'` (`contMDiffAt_extChartAt`), the analytic
map `h ∘ L` between normed spaces, and the inverse chart `e.symm` at `h (L (e' (f x))) = e x`
(`contMDiffWithinAt_extChartAt_symm_range`). For `y` in the chart source near `x`,
`e.symm (e y) = y` gives `φ (e y) = e' (f y)`, so `g (f y) = e.symm (h (L (φ (e y)))) =
e.symm (e y) = y`.
