# Closed immersions have injective differentials on points

Let `K` be a complete nontrivially normed field and let `f : X ⟶ Y` be a morphism over
`Spec K` between schemes smooth of relative dimensions `n` and `m`, with `f.left` a closed
immersion. The rational points carry the analytic atlases `smoothSchemePointCharts`, and
postcomposition `q ↦ q ≫ f` is analytic (`contMDiff_rationalSchemePointsMap`). This module shows
that its manifold derivative is injective at every point: on complex points, the closed
immersion is an analytic immersion.

## `mfderiv_comp_injective_of_isClosedImmersion`

Let `γ : E → X(K)` be a family of points, analytic at `0`, whose manifold derivative at `0` is an
injective continuous linear map `L`. Then `y ↦ γ y ≫ f` has injective derivative at `0`.

The proof uses the point derivations of `SmoothSchemeTangent`. Differentiating local regular
functions along `γ` gives the linear map `curveDerivationMap` from `E` to the point derivations of
the stalk of `X` at `γ 0`; it is injective by `curveDerivationMap_injective`, because the
derivative of `γ` is injective. Suppose `v` lies in the kernel of the derivative of
`y ↦ γ y ≫ f`. To show that the point derivation attached to `v` vanishes, evaluate it on an
element of the stalk of `X`. Since `f.left` is a closed immersion, its stalk maps are surjective
(`Scheme.Hom.stalkMap_surjective`), so this element is the image of a germ of a section `b` of
`Y` over an open `V`. By `curveDerivationMap_germ` and `localValue_comp`, the value of the
derivation is the derivative at `0` in direction `v` of `y ↦ localValue Y V b (γ y ≫ f)`. The
local value of `b` is analytic near `γ 0 ≫ f` (`contMDiffAt_of_pointEval`), so the chain rule
(`mfderiv_comp`) writes this derivative as the derivative of the local value applied to the
derivative of `y ↦ γ y ≫ f` at `v`, which is zero. Hence the point derivation is zero, and `v = 0`
by injectivity of `curveDerivationMap`.

## `mfderiv_rationalSchemePointsMap_injective`

For every point `p` of `X`, the derivative of `q ↦ q ≫ f` at `p` is injective. Let `c` be the
chart of `X(K)` at `p` and `γ y = c.symm (c p + y)`. Then `γ 0 = p`, `γ` is analytic at `0`
(`contMDiffOn_chart_symm`), and its derivative at `0` is the identity, since `c ∘ γ` agrees with
`y ↦ c p + y` near `0` (`hasMFDerivAt_iff_chart`). The previous lemma makes the derivative of
`y ↦ γ y ≫ f` at `0` injective, and by the chain rule this derivative is the derivative of
`q ↦ q ≫ f` at `p` composed with the identity.
