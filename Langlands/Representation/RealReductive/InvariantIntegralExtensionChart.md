# Exponential charts of the ρ-cover and roots on `𝔥 ∩ ⁰𝔤`

Module `Langlands.Representation.RealReductive.InvariantIntegralExtensionChart`.

Let `R` have connected real points, `𝔥` a θ-stable Cartan subalgebra, `P` a positive system,
`V = 𝔥 ∩ ⁰𝔤` (`R.cartanZeroLieAlgebra 𝔥`) and `exp~ = R.rhoCoverExp hR hh hP : V → H̃` the
exponential map of the ρ-cover `H̃ = R.rhoCover 𝔥 P`. For `x₀ ∈ H̃` the map
`Y ↦ x₀ · exp~ Y` is the exponential chart of `H̃` at `x₀`. The module translates the calculus
on `H̃` (Wallach 1988, 7.4.6–7.4.10: derivatives along `𝔥`, smoothness on subsets of the cover)
into ordinary calculus on `V`, and proves two facts about roots restricted to `V`, used to
describe the walls of the noncompact imaginary roots in a chart.

## Roots

- `cartanRoot_apply_eq_cartanZero`: for a root `α` and `X ∈ 𝔥`, `α X` equals `α` of the
  projection of `X` to `V`; a root vanishes on the split part of the centre of `𝔤`.
- `exists_apply_cartanZeroToCartan_ne_zero`: a root does not vanish identically on `V`.
- `eq_or_eq_neg_of_forall_eq_mul`: a root `β` with `β = c α` for a complex `c` and an imaginary
  root `α` is `α` or `-α`. Writing `Y = K + A` (compact plus split part), `α` is nonzero on the
  compact part, where both `α` and `β` take imaginary values, so `c` is real; the root system is
  reduced (`hasReducedCartanRoots`).
- `eq_or_eq_neg_of_forall_im_eq_zero` (**non-proportionality**): if a root `β` vanishes at all
  points of `V` where the imaginary root `α` vanishes, then `β = ±α`. On `V` the imaginary
  root `α` is `i` times a real linear form with kernel a hyperplane; `β` vanishing there is a
  multiple of it, and the previous item applies.

Consequently, near a point of a single wall `α = 0` of an imaginary root, the walls of the roots
other than `±α` are distinct hyperplanes of `V`.

## Charts

- `rhoCoverExp_zero`: `exp~ 0 = 1`; `mul_rhoCoverExp_add`:
  `x · exp~ (Y + Z) = (x · exp~ Y) · exp~ Z`.
- `cartanRootCharacter_mul_rhoCoverExp`: `ξ_α(x · exp~ Y) = ξ_α(x) e^{α(Y)}` for a root `α`.
- `rhoCoverDerivative_mul_rhoCoverExp`: the derivative `∂_Y F` at `x · exp~ Y₀` is the
  derivative of `t ↦ F (x · exp~ (Y₀ + t Y))` at `0`.
- `rhoCoverIteratedDerivative_mul_rhoCoverExp`: for a word `u`,
  `∂(u) F (x · exp~ Y₀) = lineDerivWord u (Y ↦ F (x · exp~ Y)) Y₀` (iterated directional
  derivative, `Langlands.Analysis.lineDerivWord`). Proof by induction on the word from the
  previous item.
- `contDiffAt_mul_rhoCoverExp`: if `F` is ρ-cover smooth on `U` (`IsRhoCoverSmoothOn`) and
  `x · exp~ Y₀ ∈ U`, then `Y ↦ F (x · exp~ Y)` is `C^∞` at `Y₀` (translate the chart at
  `x · exp~ Y₀`).
- `isRhoCoverSmoothOn_iff`: `F` is ρ-cover smooth on `U` if and only if every chart
  `Y ↦ F (x · exp~ Y)`, `x ∈ U`, is `C^∞` at `0`; this is the definition of
  `IsRhoCoverSmoothOn` rewritten by `rhoCoverExtend_rhoCoverCurve`.
