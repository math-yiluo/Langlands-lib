# Pointwise bounds for normalized inverse coefficients of discrete series

Module `Langlands.Representation.RealReductive.DiscreteSeriesCoefficientBound`.

This module derives the elementary consequences of the coefficient decay statement
`Langlands.RealReductive.DiscreteSeriesCoefficientDecayStatement` that the pairing of
discrete series coefficients with characters and their orbital integrals use. Here
`b = R.normalizedInverseCoefficient π x d`, that is `b(g) = d ⟪x, π(g⁻¹) x⟫` on `⁰G`
(module `NormalizedInverseCoefficient`). `Ξ = RealReductiveGroup.sphericalXi dI` is the
spherical function for a choice `dI` of Iwasawa coordinates, and `σ = R.cartanLength` is
the Cartan length. All results here are derived. They take the decay statement as an
explicit hypothesis where they need it; the module does not prove that statement.

## Results

- `continuous_inv_of_action_eq_smul`. Suppose the split component `A_G` acts on `π` through
  the scalars `(χ a)⁻¹` and `x` is a unit vector. Then the character `χ⁻¹ : A_G →* ℂˣ` is
  continuous. The statements of the pairing and of the orbital integrals write the action as
  `(χ a)⁻¹`, and they do not assume continuity of `χ`. The decay statement needs a continuous
  character acting by `χ' a`. This lemma supplies it for `χ' = χ⁻¹`.
- `norm_inner_action_inv_eq`. For `π` unitary on `⁰G`,
  `‖⟪x, π(g⁻¹) x⟫‖ = ‖⟪x, π(g) x⟫‖` for `g ∈ ⁰G`.
- `continuous_twistedOrbitFunction_id`. The orbit function `ẋ ↦ f(x⁻¹ γ x)` of a continuous
  `f` is continuous on the coset space of the centralizer.
- `integrable_twistedOrbitFunction_of_norm_le`. Suppose `f` is continuous, `‖f‖ ≤ C w`, and
  the orbit function of `w` at `γ` is integrable on the coset space, for a measure on its
  Borel σ-algebra (an opens-measurable structure suffices). Then the orbit function of `f`
  is integrable.
- `integrable_conj_of_norm_le`. Suppose `f` is continuous, `‖f‖ ≤ C w`, and `x ↦ w(x⁻¹ y x)`
  is integrable. Then `x ↦ f(x⁻¹ y x)` is integrable, and
  `∫ ‖f(x⁻¹ y x)‖ dx ≤ C ∫ w(x⁻¹ y x) dx`.
- `continuous_normalizedInverseCoefficient`. `b` is continuous on `⁰G`.
- `normalizedInverseCoefficient_inv`. For `π` unitary on `⁰G`, `b(g⁻¹) = conj (b(g))`.
- `norm_normalizedInverseCoefficient_le`. Assume `DiscreteSeriesCoefficientDecayStatement`.
  Let `R` be of inner type, `μ` a Haar measure on `⁰G`, and `π` irreducible and discrete
  series for `μ`, with `A_G` acting by `(χ a)⁻¹`. Let `x` and `d` satisfy
  `IsNormalizedInverseCoefficient`. Then for every `r ≥ 0` there is `C ≥ 0` with
  `‖b(g)‖ ≤ C Ξ(g) (1 + σ(g))^{-r}` for all `g ∈ ⁰G`.
- `nu_normalizedInverseCoefficient_lt_top`. Under the same hypotheses every order-zero
  seminorm `ν_s(b)`, `s ≥ 0`, of `b` with respect to `Ξ` and `σ` on `⁰G` is finite.

## Proofs

For `continuous_inv_of_action_eq_smul`, `⟪x, π(a) x⟫ = (χ a)⁻¹ ‖x‖² = (χ a)⁻¹`, and
`⟪x, π(a⁻¹) x⟫ = χ a`. Both are coefficients of the continuous representation restricted to
`A_G`, so they are continuous. `Units.continuous_iff` gives continuity into `ℂˣ`.

For `norm_inner_action_inv_eq`, unitarity applied to `x` and `π(g⁻¹) x` gives
`⟪π(g) x, x⟫ = ⟪x, π(g⁻¹) x⟫`. Then `norm_inner_symm` applies.

The orbit function is `Quotient.lift` of `x ↦ f(x⁻¹ γ x)`, so `continuous_quot_lift` gives
its continuity. A continuous complex function on a space with an opens-measurable structure
is almost everywhere strongly measurable. Both integrability lemmas are then
`Integrable.mono'` against `C w`. The bound on the norm integral is `integral_mono_of_nonneg`
with `integral_const_mul`.

`b(g) = d ⟪x, π((g⁻¹ : ⁰G)) x⟫` is a constant times a coefficient composed with inversion.
`continuous_coefficient` (module `Tempered`) gives continuity.

For `normalizedInverseCoefficient_inv`, `b(g⁻¹) = d ⟪x, π(g) x⟫`. Unitarity applied to
`π(g⁻¹) x` and `x` gives `⟪x, π(g) x⟫ = ⟪π(g⁻¹) x, x⟫ = conj ⟪x, π(g⁻¹) x⟫`, and `d` is
real.

For `norm_normalizedInverseCoefficient_le`, apply the decay statement to `π`, the character
`χ⁻¹`, and the `K`-finite vector `x` in both places. Continuity of `χ⁻¹` comes from
`continuous_inv_of_action_eq_smul`, and `MonoidHom.inv_apply` matches the action hypothesis.
The result is that the seminorm `ν_r` of `g ↦ ⟪x, π(g) x⟫` is finite.
`HarishChandraSchwartz.norm_le_of_nu` turns this into
`‖⟪x, π(g) x⟫‖ ≤ ν_r Ξ(g)(1 + σ(g))^{-r}`, using `sphericalXi_pos` and `cartanLength_nonneg`.
By `norm_inner_action_inv_eq` (unitarity on `⁰G` is part of `IsDiscreteSeries`), the same
bound holds for `⟪x, π(g⁻¹) x⟫`. Multiplying by `d > 0` gives the claim with
`C = d ν_r`.

For `nu_normalizedInverseCoefficient_lt_top`, the decay statement applied as above gives
`ν_s(⟪x, π(·) x⟫) < ∞`. Each term of the supremum defining `ν_s(b)` is `d` times the
corresponding term for `⟪x, π(·) x⟫`, by `norm_inner_action_inv_eq`, so
`ν_s(b) ≤ d ν_s(⟪x, π(·) x⟫) < ∞` (`ENNReal.mul_iSup`).

## Sources

The weight `Ξ⁻¹ (1 + σ)^r` is the one in the order-zero seminorms
`sup |f| Ξ⁻¹ (1 + σ)^r` that define Harish-Chandra's Schwartz space `C(G)`. See
Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966),
§9, p. 19. The bound on `b` is derived from the Library statement
`DiscreteSeriesCoefficientDecayStatement`. The remaining arguments are elementary.
