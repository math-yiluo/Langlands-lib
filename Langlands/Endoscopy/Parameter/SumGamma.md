# Normalized gamma factors of block-diagonal sums

This module states multiplicativity of the normalized gamma factor
`normalizedGamma` and of its monodromy factor `monodromyFactor` (module
`GammaCancellation`) on direct sums of L-parameters of `W_E × SL₂(ℂ)`. The
Library has no direct-sum operation on L-parameters, so a direct sum is expressed
by conjugacy to a block-diagonal matrix. The module states the result and does
not prove it.

## Statement

`SumGammaStatement` (universes `u`, `v`) is multiplicativity on direct sums,
expressed without a direct-sum operation on L-parameters: let `φ` be an
L-parameter of dimension `N` and `φs i` (`i : Fin r`) L-parameters of dimensions
`n i`, and suppose that an equivalence `e : (Σ i, Fin (n i)) ≃ Fin N` and
`g ∈ GL_N(ℂ)` satisfy `g · φ(t) = (block-diagonal matrix of the φs i (t),
reindexed by e) · g` for every `t ∈ W_E × SL₂(ℂ)`. Then for every `s ∈ ℂ`,
`monodromyFactor φ s = ∏_i monodromyFactor (φs i) s`, and for every additive
character `ψ` and Haar measure `μ`,
`normalizedGamma φ ψ μ s = ∏_i normalizedGamma (φs i) ψ μ s`. Mathematically this
is the additivity of `L`, `ε` and the monodromy correction in the representation
(see the source below). Both sides are
values of total functions, so no argument is excluded: the Library's `L(s)` is the
inverse of an Euler polynomial at `q^{-s}`, with `0⁻¹ = 0`, and a zero of the
Euler polynomial of a summand at `s` or at `1 + s` makes both sides zero.

## Source

AGIKMS (Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3), Appendix A.1, "Formulas for Artin
local factors", computes `L(s, φ)`, `ε(s, φ, ψ_E)` and
`γ_A(s, φ, ψ_E) = ε(s, φ, ψ_E) L(1+s, φ)/L(s, φ)` blockwise for
`φ ≅ ⨁_d φ_d ⊠ S_d`; each of these factors is multiplicative in `φ`. In the
Library, `normalizedGamma_factor` writes the normalized gamma factor as the
conditional Deligne epsilon value of the underlying Weil class times the monodromy
factor; the epsilon value is multiplicative by the additivity axiom
`AdditiveRelation` of `NonabelianSystem.IsSystem`, and the monodromy factor is the
product of the determinant of `-Φ q^{-s}` on `V^I / (ker N)^I` and
`L(1+s)/L(s)`, both multiplicative in the pair.
