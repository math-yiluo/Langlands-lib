# The one-parameter parametrix for vectors with prescribed curve derivatives

`Langlands.Representation.Archimedean.CurveDerivativeParametrix`, namespace
`Langlands.Archimedean.OneParameterParametrix`. The module
`Langlands.Representation.Archimedean.OneParameterParametrix` proves the expansion
`exists_sum_integral_curveProd` for smooth vectors of a representation of a Lie group. This module
proves the same expansion for a family of vectors whose orbits along finitely many one-parameter
subgroups are differentiable, with a derivative of the same family. It assumes no manifold
structure on the group and no smoothness of the full orbit map.

## Derivatives along a one-parameter subgroup

`hasDerivAt_orbit_of_hasDerivAt_zero`: let `G` be a monoid, `V` a complex normed space,
`π : G →* (V →L[ℂ] V)` and `γ : ℝ → G` with `γ(s + t) = γ(s) γ(t)`. If `t ↦ π(γ t) v` has
derivative `v'` at `0`, then it has derivative `π(γ s) v'` at every `s`.

Proof. `π(γ t) v = π(γ s) π(γ(t - s)) v`, because `π` is multiplicative and
`γ(s + (t - s)) = γ(s) γ(t - s)`. The continuous linear map `π(γ s)` (restricted to real scalars)
carries the derivative `v'` of `u ↦ π(γ u) v` at `0` to the derivative `π(γ s) v'` at `0` of the
composite. Translating the variable by `s` (`HasDerivAt.comp_sub_const`) moves this derivative to
`t = s`.

## The expansion

`exists_sum_integral_curveProd_of_hasDerivAt`: let `G` be a topological group, `V` a complex
Banach space and `π : G →* (V →L[ℂ] V)` strongly continuous (`g ↦ π(g) v` continuous for every
`v`). Let `e : W → V` be a family of vectors indexed by a type `W`, and let `ε > 0`. Let
`γ₀, …, γ_{m-1} : ℝ → G` be continuous with `γᵢ(s + t) = γᵢ(s) γᵢ(t)`, and let `Dᵢ : W → W` be
maps such that `s ↦ π(γᵢ s)(e w)` has derivative `π(γᵢ s)(e (Dᵢ w))` at every `s`, for every `i`
and `w`. Then there are `N`, words `word : Fin N → List (Fin m)` and continuous kernels `K_j` on
`ℝᵐ` with topological support in the closed `ε`-ball such that every `w` satisfies

`e w = ∑ⱼ ∫ K_j(t) • π(γ₀(t₀) ⋯ γ_{m-1}(t_{m-1}))(e (D^{word j} w)) dt`,

where `D^{[i₁, …, iₖ]} w = D_{i₁}(⋯ (D_{iₖ} w))` (`List.foldr`) and the product of the curves is
`curveProd γ t`. The words and kernels do not depend on `w`.

Proof by induction on `m`, following the proof of `exists_sum_integral_curveProd` with the
hypotheses on `e` and `D` in place of smooth vectors and Lie derivatives. For `m = 0` take one empty
word and `K = 1`; the volume of `ℝ⁰` is `1`. For `m + 1`, `γ₀(0) = 1` follows from
`γ₀(0 + 0) = γ₀(0) γ₀(0)`. The one-variable identity `eq_integral_secondKernel_add` applied to
`F(s) = π(γ₀ s)(e w)`, `F'(s) = π(γ₀ s)(e (D₀ w))` and `F''(s) = π(γ₀ s)(e (D₀ (D₀ w)))` gives
`e w = ∫ a(s) π(γ₀ s)(e (D₀ (D₀ w))) ds + ∫ b(s) π(γ₀ s)(e w) ds` with
`a = secondKernel ε` and `b = zerothKernel ε`. The induction hypothesis for the curves
`γ₁, …, γ_m` and the maps `D₁, …, D_m` expands `e (D₀ (D₀ w))` and `e w`, and
`integral_smul_sum_integral_cons` combines the expansions. The result has the `2N` words
`(word j).map succ ++ [0, 0]` and `(word j).map succ` and the kernels `a(t₀) K_j(tail t)` and
`b(t₀) K_j(tail t)`, whose supports lie in the closed `ε`-ball by
`Langlands.Analysis.DixmierMalliavin.tsupport_cons_kernel`.

## Literature

The iteration over one-parameter subgroups is that of J. Dixmier and P. Malliavin,
*Factorisations de fonctions et de vecteurs indéfiniment différentiables*, Bull. Sci. Math. (2) 102
(1978), §3, proof of Theorem 3.1. It uses the second-order one-variable identity of
`OneParameterParametrix.md` in place of their identity of infinite order.
