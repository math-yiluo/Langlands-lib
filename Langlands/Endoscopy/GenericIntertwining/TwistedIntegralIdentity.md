# An identity theorem for exponentially twisted integrals

The module concerns the integrals `I(s) = ∫ f(x) e^{⟨c(x), s⟩} dμ(x)` for `s ∈ ℂⁿ`, where
`f : X → ℂ`, `c : X → ℂⁿ` is almost everywhere strongly measurable and
`⟨c, s⟩ = Σ_k c_k s_k` is `Langlands.Analysis.Meromorphic.pairingCLM`. It proves that two
analytic relations `D_i(s) I(s) = e_i(s)`, each known only on its own open region of
absolute convergence `C_i`, are compatible on all of `ℂⁿ`.

## Results

- `exists_mem_ne_zero_of_analyticOnNhd_univ`: an analytic function `D` on a complex normed
  space that is not identically zero has a nonzero value in every nonempty open set `U`. If
  `D` vanished on `U`, it would vanish near a point of `U`, hence everywhere by the identity
  theorem on the connected space (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`).
- `mul_twistedIntegral_eq_of_isOpen`: if the integral converges absolutely on the open sets
  `C₁` and `C₂`, `C₂` is nonempty, `D` and `e` are analytic on `ℂⁿ`, `D` is not identically
  zero, and `D(s) I(s) = e(s)` for `s ∈ C₂` with `D(s) ≠ 0`, then `D(s) I(s) = e(s)` for every
  `s ∈ C₁` (with no condition on `D(s)`).
- `mul_eq_mul_of_twistedIntegral`: if the integral converges absolutely on the nonempty open
  sets `C₁` and `C₂`, and for analytic `D₁, e₁, D₂, e₂` on `ℂⁿ`, with `D₁` and `D₂` not
  identically zero, `D_i(s) I(s) = e_i(s)` for `s ∈ C_i` with `D_i(s) ≠ 0`, then
  `D₂ e₁ = D₁ e₂` on `ℂⁿ`.

## Proofs

`mul_twistedIntegral_eq_of_isOpen`. Let `Dom` be the set of `t` where the integral
converges absolutely. Every integrand is almost everywhere strongly measurable: it is the
integrand at a point `p ∈ C₂` times `exp ⟨c(x), t - p⟩`. Hence `Dom` is convex
(`Langlands.Analysis.SeveralComplex.convex_setOf_integrable`, with the convexity of
`t ↦ |f(x)| |e^{⟨c(x), t⟩}|` from `convexOn_norm_mul_cexp_linear`), and `I` is complex
differentiable on the interior of `Dom`
(`Langlands.Analysis.Meromorphic.differentiableOn_integral_mul_cexp_pairing`). Both `C₁` and
`C₂` lie in that interior. Choose `p ∈ C₂` with `D(p) ≠ 0` by the first result, fix `s ∈ C₁`
and put `L(z) = p + z (s - p)` for `z ∈ ℂ`. The preimage `Z` of the interior of `Dom` under
`L` is open and convex, hence preconnected, and contains `0` and `1`. On `Z` the function
`z ↦ D(L z) I(L z) - e(L z)` is analytic, and it vanishes near `0` because
`L⁻¹(C₂ ∩ {D ≠ 0})` is a neighbourhood of `0`. By the one-variable identity theorem it
vanishes at `1`, that is, `D(s) I(s) = e(s)`.

`mul_eq_mul_of_twistedIntegral`. By `mul_twistedIntegral_eq_of_isOpen` applied to
`D₂, e₂`, the relation `D₂ I = e₂` holds on all of `C₁`. On the nonempty open set
`C₁ ∩ {D₁ ≠ 0}` (nonempty by the first result), `D₂ e₁ = D₂ D₁ I = D₁ e₂`. The entire
function `D₂ e₁ - D₁ e₂` thus vanishes near a point, hence everywhere.

## Source and use

The continuation of the identity is the uniqueness of analytic continuation, used for the
intertwining operators of J. Arthur, *The endoscopic classification of representations:
orthogonal and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, which are
defined by convergent integrals on an open set of parameters and continued meromorphically.
The module `Langlands.Endoscopy.GenericIntertwining.UnramifiedComparison` applies
`mul_eq_mul_of_twistedIntegral` to compare two meromorphic families given by the same
integrals on different open sets of parameters. Only one-variable analytic continuation
along complex lines is used.
