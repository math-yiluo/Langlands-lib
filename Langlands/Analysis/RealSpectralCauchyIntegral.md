# Atoms of spectral integrals from their Cauchy transforms

`realSpectralCauchyIntegral μ a g z` is the Bochner integral of
`(z - a(x))⁻¹ g(x)` for a real spectral parameter `a` and a complex density
`g`. The definition is total on `ℂ`, with Lean's conventions for the inverse
and the Bochner integral. For nonreal `z`, measurability of `a` and
integrability of `g` make it an ordinary absolutely convergent Cauchy
integral, since `|z - a(x)| ≥ |Im z|`.

`tendsto_mul_realSpectralCauchyIntegral`: for measurable `a` and integrable
`g`, as `z = b + iε` approaches `b` from above (`ε → 0⁺`), multiplying the
transform by `iε` recovers the integral of `g` over the fibre `a⁻¹({b})`. The
normalized kernel `iε / (b + iε - a(x))` is bounded by one because the
imaginary part of its denominator is `ε`. It equals one on the fibre and
tends to zero off it. Dominated convergence by `‖g‖` gives the limit.

`integral_fibre_eq_of_continuous_cauchy_difference`: the two transforms may
use different measure spaces, parameters and integrable densities. Suppose
their difference agrees eventually along `z = b + iε`, `ε → 0⁺`, with a
function `F` continuous at `b`. Then the two fibre integrals at `b` are
equal, because `iε F(b + iε)` tends to zero.

On a nonzero finite-dimensional real normed space with an additive Haar
measure, the quadratic spectral parameter `c - ‖x‖^2` has null fibres
(`measure_quadratic_spectralFibre_eq_zero`). Each fibre is contained in a
sphere about the origin. The normalized Cauchy limit for an integrable density
on such a slice is therefore zero
(`tendsto_mul_realSpectralCauchyIntegral_quadratic`).

These are scalar analytic statements. They apply to integrable spectral
densities for which the comparison hypotheses hold. Langlands, *On the
Functional Equations Satisfied by Eisenstein Series*, §7, inserts the factor
`(λ - ⟨H,H⟩)⁻¹` in (7.x) and obtains differences of resolvent pairings that are
analytic for `Re λ > R² - a²`. See retained retypeset pp. 179–180 (PDF
pp. 183–184; `langlands-1976-functional-equations-eisenstein-series`).
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §II.3, p. 649 (PDF p. 46;
`moeglin-waldspurger-1989-residual-spectrum`), invoke this argument of
Langlands after (7.x) and the proof of 7.5 to remove the truncation parameter
from the decomposition of the scalar product. After the Corollaire they
identify the discrete contribution with the terms for which `Z(p)` is a point.
The fibre extraction compares atoms of two such spectral expressions. The
quadratic null-fibre result says that slices `Z(p)` of positive dimension
contribute no atoms.
