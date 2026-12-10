# The regular part of a holomorphic function on the punctured plane

A function `φ` holomorphic on `ℂ \ {0}` is the sum of an entire function and a function tending
to `0` at infinity, and this decomposition is unique. This is the Laurent decomposition of `φ` on
the annulus `0 < |ζ| < ∞` into its nonnegative and its negative part; see for instance Ahlfors,
*Complex Analysis*, Chapter 5, §1.3 (Laurent series). The module constructs the entire summand by
a Cauchy integral, without Laurent coefficients, and proves the properties used to build Čech
homotopies of holomorphic functions in one variable at a time (the module
`ProjectiveSpaceTwistRegularPart`).

Everything lives in the namespace `Langlands.ComplexAnalysis.RegularPart`. Every result below
assumes that the functions involved are holomorphic on `ℂ \ {0}` (`DifferentiableOn ℂ φ {0}ᶜ`),
except `regPartR_congr`, `regPart_congr`, `regPart_zero`, `mem_compl_zero_of_mem_sphere`,
`regPart_of_differentiable` (which assumes `φ` entire) and `regPart_eq_of_eqOn` (which assumes
the comparison function entire).

## Definitions

- `regPartR φ R x` is the Cauchy integral `(2πi)⁻¹ ∮_{|ζ| = R} (ζ - x)⁻¹ φ ζ` over the circle of
  radius `R` about `0` (Mathlib's `circleIntegral`).
- `regPart φ x` is `regPartR φ (‖x‖ + 1) x`, the *regular part* of `φ` at `x`. It is defined for
  every `φ`; it depends only on the values of `φ` on `ℂ \ {0}` (`regPart_congr`; `regPartR_congr`
  for a single circle).

## Main results

- `regPartR_eq`: for `‖x‖ < r ≤ R` the integrals over the circles of radii `r` and `R` agree.
  The integrand `ζ ↦ (ζ - x)⁻¹ φ ζ` is holomorphic on a neighbourhood of the closed annulus
  `r ≤ |ζ| ≤ R`, and Mathlib's Cauchy theorem for annuli
  (`circleIntegral_eq_of_differentiable_on_annulus_off_countable`) applies. Consequently
  `regPart_eq_regPartR`: `regPart φ x = regPartR φ R x` for every `R > ‖x‖`.
- `differentiable_regPart`: `regPart φ` is entire. Near `x₀` it agrees with `regPartR φ R` for
  `R = ‖x₀‖ + 1`, which is differentiable inside the circle by Mathlib's
  `hasDerivAt_circleIntegral_sub_inv_smul`.
- `sub_regPart_eq`: for `0 < r < ‖x‖` the principal part is
  `φ x - regPart φ x = -(2πi)⁻¹ ∮_{|ζ| = r} (ζ - x)⁻¹ φ ζ`. The proof applies the annulus version
  of Cauchy's theorem to the slope function `dslope φ x`, which is continuous on the closed annulus
  `r ≤ |ζ| ≤ ‖x‖ + 1` and holomorphic off `x`, and evaluates `∮ (ζ - x)⁻¹` on both circles.
- `norm_sub_regPart_le`: if `0 < r < ‖x‖` and `‖φ‖ ≤ C` on the circle of radius `r`, then
  `‖φ x - regPart φ x‖ ≤ r · C / (‖x‖ - r)`.
- `regPart_eq_self_of_bounded` (Riemann's removable singularity theorem in the form used here):
  if `φ` is bounded on `0 < |ζ| < ε` for some `ε > 0`, then `regPart φ x = φ x` for every
  `x ≠ 0`. Let `r → 0` in
  `norm_sub_regPart_le`.
- `tendsto_sub_regPart`: the principal part `φ - regPart φ` tends to `0` along `cocompact ℂ`, by
  `norm_sub_regPart_le` for `r = 1`.
- `regPart_eq_of_tendsto` (uniqueness): an entire `h` with `φ - h → 0` at infinity equals
  `regPart φ`. The difference `regPart φ - h` is entire and tends to `0` at infinity, hence is
  constant by Liouville's theorem (Mathlib's `Differentiable.eq_const_of_tendsto_cocompact`), so
  zero.
- Consequences of uniqueness: `regPart_of_differentiable` (an entire function is its own regular
  part), `regPart_eq_of_eqOn`, linearity `regPart_add`, `regPart_const_mul`, `regPart_neg`,
  `regPart_sub`, `regPart_zero`, `regPart_finset_sum`, and `regPart_comp_mul`: for `c ≠ 0`,
  `regPart (t ↦ φ (c t)) = (x ↦ regPart φ (c x))`.

The auxiliary lemmas record: `mem_compl_zero_of_mem_sphere`, the circle of radius `R > 0` misses
`0`; `differentiableAt_cauchyKernel`, the Cauchy kernel `ζ ↦ (ζ - x)⁻¹ φ ζ` is holomorphic at
every `ζ ∉ {0, x}`; `circleIntegrable_cauchyKernel`, it is circle integrable over the circle of
radius `R > 0` when `‖x‖ ≠ R`.
