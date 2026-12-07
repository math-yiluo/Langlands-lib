# The normalized operator of segment quotients as a restricted operator, at a point

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntertwining`,
for `GL_N(F)` with `F = ℝ` or `ℂ`, in the setting of
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`: blocks are representations
on spaces of smooth functions, `I(π, s)` is the `(𝔤, K)`-module `inducedKFinite π s` of the
block induction, and MW's normalized operators are given by `IsNormalizedPresentation`,
`IsNormalizedHolomorphicAt` and `IsNormalizedValue` for an archimedean parameter system `S` and
the additive character `ψ_c`, `c ∈ Fˣ`. The module states the result and does not prove it.

## Data

Let `π_i` (`i < m`) be irreducible admissible blocks of `GL_{n_i + 1}(F)` that are discrete
series in the sense of MW §I.3 (`IsDiscreteSeriesBlock S (π i) t` for some real `t`), let
`x_i ∈ ℝ`, `k_i ∈ ℕ`, and let `J_i` be a block of `GL_{(k_i + 1)(n_i + 1)}(F)` realizing MW's
`J(π_i, x_i, x_i + k_i)`: `IsSegmentQuotient (J i) (π i) (k i) _ rfl (x i)`, an irreducible
admissible quotient of `π_i[x_i + k_i] × ⋯ × π_i[x_i]`. The blocks `J_i` form the family
`J` on `segmentBlockShape n k`, and `I(J, s)` is the induction of
`J_1[s_1] ⊗ ⋯ ⊗ J_m[s_m]`.

The data `w' ∈ S_r` (`r = ∑ (k_i + 1)`), `μ(t)_i = t_i + x_i + k_i/2`, the segment parameter
`λ(t)` (`segmentParameter k (μ t)`), the repeated family `δ = segmentBlocks k π` of the `r`
factors (`π_i` repeated `k_i + 1` times, segment after segment), `π' = w'⁻¹ δ`,
`λ'(t) = w'⁻¹ λ(t)`, `ρ = w'π'`, the reversal `w = segmentReversal k` of every segment and the
shapes `S₂`, `S₃` are those of
`DiscreteSeriesSegmentDiagramFor` in `Archimedean.GenericSegmentInputs`, written with the same
`let` bindings, so that the families below are literally the families of that statement:

- `H₂` presents `A₂(t) = N(w, w'π', w'λ'(t))`, restricted to `t ∈ ℂ^m`;
- `H₆` presents `N(σ, ww'π', ww'λ'(t))`, restricted to `t ∈ ℂ^m`.

For `τ ∈ S_m`, the permutation `σ ∈ S_r` is `refinedPermutation` for `segmentBlockShape n k`,
refined in every block `i` into `k_i + 1` blocks of rank `n_i + 1`
(`BlockShape.uniform (k i + 1) (n i + 1) _`), and `τ`: it moves the `k_i + 1` factors of
segment `i` whole to the place `τ i` and keeps their order. This is the whole-segment
permutation of §I.10, printed p. 639, that MW attach to `σ' ∈ S_m`. Its source positions are
numbered in the original list of segments and its target positions in the list reordered by
`τ`. When the segments have different lengths, `τ ↦ σ` is not a group homomorphism
`S_m → S_r`. For example, swapping two segments of lengths `1` and `2` sends the positions
`(1, 2, 3)` to `(3, 1, 2)`, a permutation of order three.

## Statement

`SegmentQuotientIntertwiningAtPointFor F S` says: for every family of maps
`E(t) : I(J, t) → I(ww'π', ww'λ'(t))` of `(𝔤, K)`-modules (`InducedMap`) that

- is given by one linear map `e` on the compact charts
  (`compactRestriction (E t f) = e (compactRestriction f)` for all `t` and `f`),
- is injective for every `t`, and
- has the image of `A₂(t)` as image at every `t` where `A₂` has a value,

let `HN` be the property of presentations `Q` of a family `I(J, t) → I(σww'π', σww'λ'(t))` that
`den₆(t) • Q.num(t) f = Q.den(t) • num₆(t) (E(t) f)` for all `t` and `f`, for some presentation
`(den₆, num₆)` with property `H₆`; this is the family `N_σ(t) = N(σ, ww'π', ww'λ'(t)) ∘ E(t)`
of `DiscreteSeriesSegmentDiagramFor`. If `N_σ` is holomorphic at `s` (`IsHolomorphicAt HN s`),
then

- `N(τ, J, ·)` is holomorphic at `s` (`IsNormalizedHolomorphicAt S c τ J s`), and
- for every value `A` of `N(τ, J, ·)` at `s` and every value `Aσ` of `N_σ` at `s`, there are
  linear maps `T₁ : I(J, s) → I(J, s)` and `T₂ : I(τJ, τs) → I(σww'π', σww'λ'(s))` that are maps
  of `(𝔤, K)`-modules (`HarishChandraPair.coefficientIntertwiners`), with `T₁` bijective and
  `T₂` injective, such that `Aσ ∘ T₁ = T₂ ∘ A`.

`SegmentQuotientIntertwiningAtPointStatement` is the conjunction of the cases `ℝ` with
`realParameterSystem` and `ℂ` with `complexParameterSystem`.

## Mathematical origin

Mœglin and Waldspurger, §I.10, printed p. 639, in the proof of the Proposition: "On peut
identifier S_m à un sous-groupe de S_{r'}. En se reportant à la démonstration du lemme I.8, on
voit que `N(σ', J, ·)` n'est autre que l'opérateur `N_{σ'}(·)`." Here `σ' ∈ S_m` is the
permutation of the blocks (`τ` above) and `J = J_1 ⊗ ⋯ ⊗ J_m`. In `N_{σ'}`, MW read `σ'` as
the permutation of the `r'` segment factors that moves each segment whole, which is `σ` above.
So `N_{σ'}` is the operator `N_σ` of Lemma I.8, the restriction of `N(σ, ww'π', ww'λ'(t))` to
the image of `I(J, t)`.

The identification comes from the following facts. The image of `A₂(t)` is the induction of the
images of the segment operators, that is of the `J_i[t_i]` realized inside
`π_i[x_i + t_i] × ⋯ × π_i[x_i + k_i + t_i]`, so `E(t)` is, up to an automorphism of `I(J, t)`,
the induction `E_J(t)` of these inclusions. The unnormalized operator of `σ` restricted to the
image of `E_J(t)` is the unnormalized operator of `τ` on `I(J, t)` followed by the analogous
inclusion `E'_J(t)` of `I(τJ, τt)`, since `σ` moves whole segments and its inversions are the
pairs of factors over the inversions of `τ`. The normalizing factor of `σ` is the product, over
these pairs, of the Rankin–Selberg factors of the discrete series factors, which is the
normalizing factor of `τ` for the blocks `J_i`, whose Langlands parameters are the sums of those
of the `π_i[x_i + j]` (MW §I.2 (5), printed p. 609). Hence `N_σ(t) ∘ T(t) = E'_J(t) ∘ N(τ, J, t)`
for an automorphism `T(t)` of `I(J, t)` given by a fixed map on the compact charts, and at a
point `s` of holomorphy of `N_σ` this gives the holomorphy of `N(τ, J, ·)` and the relation of
the values with `T₁ = T(s)` and `T₂ = E'_J(s)`.

The statement is pointwise, in the form of `RefinedIntertwiningAtPointFor` in
`Archimedean.RefinedIntertwiningAtPoint`. It quantifies over every admissible family `E`
because `DiscreteSeriesSegmentDiagramFor` provides such a family without specifying it further;
the bijective map `T₁` absorbs the difference between `E` and `E_J`.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
  §I.8, printed pp. 633–634, §I.10, printed p. 639, and §I.2 (5), printed p. 609
  (`moeglin-waldspurger-1989-residual-spectrum`, PDF page = printed page − 603).
