# Central elements from traces of powers of the regular representation

For a linear real reductive group with Lie algebra `𝔤 ⊆ 𝔸`, this module builds explicit
elements of the centre `Z(𝔤_ℂ)` of the enveloping algebra and their symbols in `S(𝔤_ℂ)`. They
are the "trace powers" of a Casimir-type matrix. Let `Y₁, …, Y_N` be a basis of `𝔤`, orthonormal
for `lieTraceForm` and adapted to the Cartan decomposition `𝔤 = 𝔨₀ ⊕ 𝔭`
(`InfinitesimalBound.IsAdapted`), with signs `s_a = 1` on `𝔭` and `s_a = -1` on `𝔨₀`. Let `M(x)`
be the matrix of left multiplication by `x` on `𝔸` in the basis `Module.finBasis ℝ 𝔸`
(`regularMatrix`). The matrix
`Ω = ∑ₐ s_a (1 ⊗ Y_a) M(Y_a)` has entries in `U(𝔤_ℂ)` (`envelopingTraceMatrix`), and
`tr(Ω^m)` is `tracePowerElement`.

## Main results

- `traceMatrix`, `map_traceMatrix`, `map_trace_pow`: the matrix `∑ₐ sₐ M(a) e(a)` over a complex
  algebra `E`, and its compatibility with algebra maps.
- `commute_trace_pow_of_bracket`: suppose `[diag x, Ω] = -[N, Ω]` for a real matrix `N`. Then
  `x` commutes with every `tr(Ω^m)`. Indeed `diag x + N` commutes with `Ω^m`, and
  `tr [N, Ω^m] = 0` because the entries of `N` are central scalars.
- `sum_sign_antisymm_eq_zero`: the identity of sums behind the invariance of `Ω`. If
  `s_i c_{ji} + s_j c_{ij} = 0`, the two double sums that arise cancel.
- `regularMatrix_trace_pow`: `tr(M(x)^m) = Tr_{𝔸/ℝ}(L_{x^m})`.
- `tracePowerElement_mem_envelopingCenter` (**traces of powers are central**): for an adapted
  orthonormal basis, every `tr(Ω^m)` lies in `Z(𝔤_ℂ)`.
- `generatorTraceMatrix`, `envelopingTraceMatrix_eq_map`: the matrix
  `∑ₐ s_a M(Y_a) (1 ⊗ Y_a)` with entries in `𝔤_ℂ`, whose image in `U(𝔤_ℂ)` is `Ω`.
- `symbolTracePower`: the element `tr(Ω̂^m)` of `S(𝔤_ℂ)`, where `Ω̂` is the same matrix viewed in
  the symmetric algebra. It is the image of `tr(Ω^m)` in degree `m`.

## Proof of centrality

It suffices to show that each generator `1 ⊗ X` with `X ∈ 𝔤` commutes with `tr(Ω^m)`, since
`c ⊗ X = c (1 ⊗ X)` and these elements generate `U(𝔤_ℂ)`. Write `[X, Y_i] = ∑_j c_{ji} Y_j`. On
the regular side, `M` is multiplicative, so `[M(X), M(Y_i)] = ∑_j c_{ji} M(Y_j)`. On the
enveloping side, `[1 ⊗ X, 1 ⊗ Y_i] = ∑_j c_{ji} (1 ⊗ Y_j)`. The trace form is invariant, and
`Y` is orthonormal with `†Y_a = s_a Y_a`. Together these give `s_i c_{ji} + s_j c_{ij} = 0`. With
`sum_sign_antisymm_eq_zero`, this yields `[1 ⊗ X, Ω] = -[M(X), Ω]` entrywise, and
`commute_trace_pow_of_bracket` concludes.

Origin: the construction is internal to the Library. It supplies central elements whose symbols
restrict to power sums on the split part of a minimal parabolic pair (`SymbolInvariantIntegrality`).
This is what the proof of `CentralCharacterAdmissibilityStatement` (Wallach, *Real Reductive
Groups I*, 1988, Corollary 3.4.7) in `CentralCharacterAdmissibilityProof` needs.
