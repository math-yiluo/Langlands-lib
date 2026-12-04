# Continuation values of a function that is an explicit factor times another

Module `Langlands.Analysis.Meromorphic.ContinuationFactor`, namespace
`Langlands.Analysis.Meromorphic`. It has no automorphic input. It extends the module
`Langlands.Analysis.Meromorphic.TwistedIntegralContinuation`, whose notions
`IsConvexHolomorphicOn J C` (for every complex linear isomorphism `e : ℂⁿ ≃ X`, the preimage
`e⁻¹(C)` is convex and `J ∘ e` is holomorphic on its interior) and `HasContinuationValue J C ω₀ v`
(`v` is a value at `ω₀` of the meromorphic continuation of `J` from `C`) it uses.

## Purpose

Lapid (*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, 2011, §7,
p.324) evaluates the signed summands `(−1)^{dim 𝔞_Q^G} I_Q(·, ·, τ̂_Q, T, ω)` of `J_1(T, ω)`, for
pairs of constant-term contributions of Eisenstein series, as the unsigned factor
`vol(𝔞_Q^G / L_Q) e^{⟨Λ + ω, T_Q⟩} / ∏_α ⟨Λ + ω, α^∨⟩` times the regularized Levi integral
`∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`. There `T ∈ 𝔞_0^G` (p.318) and `T_Q` is the projection of
`T` to `𝔞_Q`. For an arbitrary truncation parameter `T ∈ 𝔞_0` and automorphic forms on which the
split component of `M_Q(𝔸)` acts by characters, the proposition
`RegularizedTruncatedInnerProductFactorizationStatement` asserts that `I_Q(φ, ψ, τ̂_Q, T, ω)`
itself is

`(−1)^{dim 𝔞_Q^G} vol(𝔞_Q^G / L_Q) e^{⟨Λ + ω, (T − T_G)_Q⟩} / ∏_α ⟨Λ + ω, α^∨⟩`

times the Levi integral, where `(T − T_G)_Q` is the projection of `T − T_G` to `𝔞_Q`; it equals
`T_Q` when `T ∈ 𝔞_0^G`. For general `T` the exponent must be taken at `T − T_G`, since a shift of
`T` by `b ∈ 𝔞_G` would multiply `e^{⟨Λ + ω, T_Q⟩}` by `e^{⟨Λ + ω, b⟩}`, which need not be `1`.
One minus sign comes from each convergent half-line integral
`∫_0^∞ e^{tz} dt = −z⁻¹`, `Re z < 0`. Both sides are
defined by meromorphic continuation, and the identity of the convergent integrals holds only where
both converge and `Re ⟨Λ + ω, α^∨⟩ < 0`. This module contains the formal step from the identity of
convergent integrals to the identity of continuation values. The statements are internal; the
proofs are the identity theorem in the form of
`IsConvexHolomorphicOn.eq_of_isMeromorphicInCoordinatesOn`.

## Meromorphy of exponentials and inverses of affine functions

* `dense_setOf_affine_ne_zero_of_exists`: for a linear form `ℓ` on a complex normed space and `c ∈ ℂ` such
  that `s ↦ c + ℓ(s)` is not identically zero, the set `{s | c + ℓ(s) ≠ 0}` is dense. A zero
  `s₀` is the limit of the points `s₀ + t (s₁ − s₀)`, `t → 0`, where the function takes the value
  `t (c + ℓ(s₁)) ≠ 0`.
* `isMeromorphicOn_inv_affine`: on a finite-dimensional complex normed space, `s ↦ (c + ℓ(s))⁻¹`
  is meromorphic (`IsMeromorphicOn`) with domain of holomorphy `{s | c + ℓ(s) ≠ 0}`; the
  denominator `c + ℓ` and the numerator `1` serve on the whole space.
* `isMeromorphicInCoordinatesOn_cexp_affine`: for a linear form `L` on a finite-dimensional
  complex vector space `X`, `ω ↦ exp(c + L(ω))` is meromorphic in linear coordinates with domain
  of holomorphy `X`.
* `isMeromorphicInCoordinatesOn_inv_affine`: `ω ↦ (c + L(ω))⁻¹` is meromorphic in linear
  coordinates with domain of holomorphy `{ω | c + L(ω) ≠ 0}`, if `c + L` is not identically zero.
* `isMeromorphicInCoordinatesOn_finsetProd`: a finite product of functions meromorphic in linear
  coordinates is meromorphic in linear coordinates on the intersection of the domains of
  holomorphy (induction with `IsMeromorphicInCoordinatesOn.mul`).

## Continuation values of a product

Here `X` is a complex vector space, `J_L`, `J_G`, `fac : X → ℂ` and `C_L`, `C_G`, `U_f ⊆ X`.

* `HasContinuationValue.mul_factor`. Suppose `IsConvexHolomorphicOn J_L C_L`, so that in every
  linear coordinate system `C_L` is convex and `J_L` is holomorphic on its interior. Suppose that
  `fac` is meromorphic in linear coordinates with domain of holomorphy `U_f`, and there is a
  nonempty set `W ⊆ C_L ∩ C_G`, open in linear coordinates, on which `J_G = fac · J_L`. If `v` is
  a value at `ω₀ ∈ U_f` of the continuation of `J_L` from `C_L`, then `fac ω₀ · v` is a value at
  `ω₀` of the continuation of `J_G` from `C_G`.
  Proof: let `I` continue `J_L`, with domain of holomorphy `U ∋ ω₀`. Then `fac · I` is meromorphic
  in linear coordinates with domain `U_f ∩ U`. On `W ∩ U`, which is open in coordinates and
  nonempty because `U` is dense in coordinates, `I = J_L` by
  `IsConvexHolomorphicOn.eq_of_isMeromorphicInCoordinatesOn`, so `fac · I = J_G` there.
* `HasContinuationValue.mul_factor_of_shift`. Suppose `IsConvexHolomorphicOn J_L C_L` and that
  `fac` is meromorphic in linear coordinates with domain `U_f`. Let `Z` be open in
  linear coordinates with `J_G = fac · J_L` on `C_L ∩ Z` and `C_L ∩ Z ⊆ C_G`, and let `N` be a
  set of translations with `C_L + η ⊆ C_L` for `η ∈ N`, such that every point of `X` has a
  translate by an element of `N` in `Z`. Then every value `v` at `ω₀ ∈ U_f` of the continuation
  of `J_L` gives the value `fac ω₀ · v` of the continuation of `J_G` from `C_G`.
  Proof: the given continuation agrees with `J_L` on a nonempty set `W₀ ⊆ C_L` open in
  coordinates. Choose `ω₁ ∈ W₀` and `η ∈ N` with `ω₁ + η ∈ Z`. The set `(W₀ + η) ∩ Z` is open in
  coordinates, contains `ω₁ + η`, and lies in `C_L ∩ Z`; apply the previous theorem to it.

In the application `C_L` is the region of absolute convergence of the Levi integral, which only
depends on the restriction of `ω` to the kernel of the projection to `𝔞_Q`; `N` consists of the
parameters that factor through this projection, and `Z` is the region
`Re ⟨Λ + ω, α^∨⟩ < 0` for the simple roots `α` outside `M_Q`.
