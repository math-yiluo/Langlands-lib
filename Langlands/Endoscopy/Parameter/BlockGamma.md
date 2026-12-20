# The monodromy factor of a block-diagonal L-parameter

This module states the block formula for Arthur's modified gamma factor of an
L-parameter of `W_E × SL₂(ℂ)`, after its epsilon value has been removed. The
source is AGIKMS (Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets*, arXiv:2410.13504v3), Appendix A.1,
"Formulas for Artin local factors": for `φ ≅ ⨁_d φ_d ⊠ S_d`,

```
γ_A(s, φ, ψ_E) = ∏_d (ε(φ_d) q_E^{c(φ_d)(1/2 - s)})^d
                 ∏_{μ ∈ X(φ_d)} (-q_E^{1/2 - s - μ})^{d-1}
                   ζ_E(s + μ + (d+1)/2) / ζ_E(s + μ + (d-1)/2),
```

where `φ_d^{I_E} ≅ ⨁_{μ ∈ X(φ_d)} |·|_E^μ`. The statement here concerns the
second product, which is the Library's `monodromyFactor` (module
`GammaCancellation`): `arthurGamma (pairL A Φ) (quotientValue A Φ)` for the
Artin-convention pair `A = artinFactorPair φ` and the chosen geometric Frobenius
`Φ = parameterFrobenius`, that is `det(-Φ q^{-s} | V^I / (ker N)^I) · L(1+s)/L(s)`.
The first product is the epsilon value of the underlying Weil representation;
`normalizedGamma_factor` separates it, and `normalizedGamma_div` cancels it in a
quotient of two normalized gamma factors whose infinitesimal parameters are
intertwined. For sums of arbitrary L-parameters, the module `SumGamma` states
multiplicativity of the monodromy factor and of the normalized gamma factor. This
module states the block formula and does not prove it.

## Definitions

- `blockTerm q z d s`, with `R = √q` and `T = exp(-s log q) = q^{-s}`, is
  `(-(R T z))^(d-1) · (1 - z T / R^(d-1)) / (1 - z T / R^(d+1))`. Writing
  `z = q^{-μ}`, this is `(-q^{1/2 - s - μ})^{d-1} ζ(s + μ + (d+1)/2) / ζ(s + μ + (d-1)/2)`
  with `ζ(s) = (1 - q^{-s})^{-1}`, the factor of one `μ` and one `d` above. It is
  a function on all of `ℂ` with Lean's total division.
- `weilSpectrum τ` is the multiset of roots of the characteristic polynomial of
  `kernelOperator (artinFactorPair τ) (inertia F E) Φ`, the eigenvalues with
  multiplicity of `Φ` on the inertia-fixed monodromy kernel of the
  Artin-convention pair of `τ`. When `τ` is trivial on the Deligne factor the
  monodromy is zero and this is the whole inertia-fixed space; its elements
  play the role of the `q_E^{-μ}`, `μ ∈ X(τ)`.
- `blockEntry τ c d t x y` is the matrix entry, in coordinates `Fin h × Fin d`, of
  the block `τ |·|^{c/2} ⊠ S_d` at `t = (w, x)`: the entry of `τ(w, 1)` times
  `((artinNorm F E).half w)^c` times `GlobalGL.arthurEntry d x`, the Library's
  matrix of `S_d`. The integer `c` is twice the real exponent of the twist.
- `blockFamily τ c d t` is the block-diagonal matrix (`Matrix.blockDiagonal'`)
  of these blocks, indexed by `Σ i, Fin (h i) × Fin (d i)`.

## Statement

`BlockGammaStatement` (universes `u` of the p-adic field and `v` of the
coordinate carrier of `artinFactorPair`): let `φ` be an L-parameter of dimension
`N`, and `τ i` (`i : Fin r`) L-parameters of dimensions `h i` with
`(τ i)(1, x) = 1` for every `x ∈ SL₂(ℂ)`, `c i ∈ ℤ`, `d i ≥ 1`. Suppose that an
equivalence `e : (Σ i, Fin (h i) × Fin (d i)) ≃ Fin N` and `g ∈ GL_N(ℂ)` satisfy
`g · φ(t) = (blockFamily τ c d t reindexed by e) · g` for every
`t ∈ W_E × SL₂(ℂ)`. Then for every `s ∈ ℂ`

```
monodromyFactor φ s = ∏_i ∏_{z ∈ weilSpectrum (τ i)} blockTerm q (z · √q^{-c i}) (d i) s,
```

with `q = residueCardinality F E`.

## Conventions checked

The factor `√q^{-c}` reflects `X(φ |·|^{s₀}) = X(φ) + s₀` with `s₀ = c/2`: the
Artin norm of the geometric Frobenius is `q`, and the Artin-convention pair is the
dual of the geometric one, so the twist multiplies the eigenvalues of `Φ` by
`√q^{-c}`. With the Library's `arthurEntry` the diagonal element
`diag(a, a⁻¹)` acts on the `m`-th basis vector by `a^(d-1-2m)` and the upper
root lowers the index, so on the dual pair the monodromy kernel of
`τ ⊠ S_d` has `Φ`-eigenvalues `z √q^{-(d-1)}` and the quotient
`V^I / (ker N)^I` contributes `(-√q T z)^(d-1)` for each `z`. For the trivial
character and `d = 1` the formula gives `(1 - T)/(1 - T/q)`, and for the
Steinberg parameter `S_2` it gives `(-√q T)(1 - T/√q)/(1 - T/√q^3)`. These are
`ζ(s+1)/ζ(s)` and the factor `-q^{1/2-s} L(1+s, St_2)/L(s, St_2)` of
`γ_A(s, St_2)` left after removing the epsilon value of `|·|^{1/2} ⊕ |·|^{-1/2}`.
