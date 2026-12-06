# Restricting a presentation that is regular at a point

## Content

* `MeromorphicFamily.pullback P θ₀ hθ₀ h` is the composite of a presentation
  `P` of a family along parameter maps `θ, θ'` with an entire map
  `θ₀ : ℂ^κ → ℂ^ι` (`Differentiable ℂ θ₀`), provided `P.den ∘ θ₀` is not
  identically zero (`h`). Its denominator is `P.den ∘ θ₀`, and its chart
  numerator at `t` is `P`'s chart numerator at `θ₀ t`. Both remain entire after
  precomposition with `θ₀`: the denominator as a function of `t`, and each
  evaluation of the compact-chart numerator. Its operator numerator at `t` is the
  operator numerator `P.num (θ₀ t)` of `P` at `θ₀ t`, and its chart at `t` is
  `P.chart (θ₀ t)`.
* `exists_restricted_regular IsP θ₀ hθ₀ P hP t hreg`: if `P` satisfies `IsP` and
  `P.den (θ₀ t) ≠ 0`, then there is a presentation `Q` of the family restricted
  along `θ₀` (`IsRestrictedPresentation IsP θ₀ Q`) with `Q.den t ≠ 0` and
  `Q.value t = P.value (θ₀ t)`.

## Proof

Take `Q = P.pullback θ₀`. The restriction conditions of `IsRestrictionOf` hold:
`θ₀` is continuous, the set where `P.den ∘ θ₀` does not vanish is dense by
`dense_ne_zero_of_differentiable` (it is entire and nonzero at `t`), and the
numerator relation `P.den (θ₀ t) • Q.num t = Q.den t • P.num (θ₀ t)` holds by
definition. The denominator and value of `Q` at `t` are those of `P` at `θ₀ t`.

In MW's §I.11 the parameter map is `t ↦ w'⁻¹λ(t)`. It is complex affine, hence
entire: before the permutation, each coordinate is `k_i/2 - c + t_i` (MW §I.8,
p. 633), a constant plus a coordinate of `t`. So holomorphy of a normalized
operator at `w'⁻¹λ(s)` (Proposition I.10) gives holomorphy of its restriction at
`s`.
