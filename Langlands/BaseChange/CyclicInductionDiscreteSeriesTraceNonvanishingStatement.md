# A transferable regular test function with nonzero trace on a discrete series

`Langlands.BaseChange.CyclicInductionDiscreteSeriesTraceNonvanishingStatement` states the local
assertion of Henniart–Herb, §8.12: a discrete series of `GL_m(E)` has nonzero trace on some
test function that is supported in the elements regular semisimple in `GL_{md}(F)` and
satisfies the transfer condition of Theorem 3.8 (ii). The file states the proposition and
does not prove it.

## Statement

The universes are `u` for the base field `F`, `v` for the extension `E` and `uW` for the space
of `τ`. The data are those of `CyclicInductionDiscreteSeriesLiftStatement`: a nonarchimedean
local field `F` of characteristic zero, a nonarchimedean local field `E` that is a
finite-dimensional `F`-algebra with its module topology, `σ₀ : E ≃ₐ[F] E` with
`IsCyclicAlgebra σ₀ d`, an integer `m > 0`, a continuous `κ : Fˣ →* Circle` with kernel
`LocalClassField.normSubgroup F E`, a basis `b : Module.Basis (Fin d) F E`, and `e₀ ≠ 0` in `E`
with `σ₀ e₀ = (−1)^{m(d−1)} e₀`.

For every irreducible representation `τ` of `GL_m(E)` on `W : Type uW` with
`hτ : JacquetLanglands.IsSquareIntegrable τ` and every Haar measure `μH` on `GL_m(E)` (Borel
σ-algebra), the statement asserts that there is a Schwartz–Bruhat function `f` on `GL_m(E)`
such that

1. `f h ≠ 0` implies that `restrictionEmbedding b m h` is regular semisimple in `GL_{md}(F)`;
2. `IsKappaTransferCompatible b κ σ₀ e₀ μH f`: for `x ∈ GL_{md}(F)` and `γ, γ'` in `GL_m(E)`
   with regular semisimple image and image of `γ'` equal to `x⁻¹ γ x`, the orbital integrals of
   `f` satisfy `Λ(f, γ') = Δ(γ') Δ(γ)⁻¹ κ(det x)⁻¹ Λ(f, γ)` for corresponding measures, with the
   transfer factor `inductionTransferFactor b κ σ₀ e₀`;
3. `Character.distribution μH τ hτ.isAdmissible f ≠ 0`, that is, `tr τ(f) ≠ 0`.

By `CyclicInductionRegularTransferStatement` (Theorem 3.8 (ii)), items 1 and 2 give, for every
Haar measure `μG` on `GL_{md}(F)`, a Schwartz–Bruhat function on `GL_{md}(F)` supported in the
regular semisimple set that matches `f`. The module
`Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftReduction` uses this to show that the
constant of `CyclicInductionDiscreteSeriesGlobalComparisonStatement` is nonzero.

## The argument in the source

Let `Θ_τ` be the character of `τ` on the regular set. The characters `Θ_τ ∘ g`, for `g` in
`Gal(E/F)` modulo the stabilizer of `τ`, are linearly independent on the regular elliptic set,
so there is a regular elliptic `δ` in `GL_m(E)`, regular in `GL_{md}(F)`, with
`Σ_g Θ_τ(g δ) ≠ 0`, the sum over `Gal(E/F)`. Choose a small compact open neighbourhood `V` of
`δ` on which every `Θ_τ ∘ g` is constant, whose translates `g(V)` are pairwise disjoint and
whose elements are elliptic and regular in `GL_{md}(F)`, and let `f` be the characteristic
function of the union of the `g(V)`. Then `tr τ(f) = μH(V) Σ_g Θ_τ(g δ) ≠ 0`. Elements of
`GL_m(E)` that are conjugate in `GL_{md}(F)` to `δ' ∈ V` are conjugate in `GL_m(E)` to one of
the `g(δ')`, and from this Henniart–Herb conclude that `f` satisfies the condition of
Theorem 3.8 (ii). The trace does not depend on the choice of Haar measure up to a positive
factor, and the condition of Theorem 3.8 (ii) does not depend on it, so the statement holds
for every `μH`.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`.
§8.12 (printed p. 178); Theorem 3.8 (printed p. 142).
[DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
