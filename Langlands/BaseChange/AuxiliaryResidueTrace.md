# Traces in an unramified extension

Let `E/F` be an extension of nonarchimedean local fields with an `F`-basis
`b` of `E` which is an integral basis (`IsIntegralBasis b`). This module
studies the trace `Tr_{E/F}` on integers and the additive character
`ψ ∘ Tr_{E/F}` of `E`, for an additive character `ψ` of `F`. In the
auxiliary construction of Henniart–Herb, *Automorphic induction for GL(n)*,
Appendix A.1 (printed pp. 185–186), this character of `E` forms the inducing
character on the principal congruence subgroup `K_a(E) = 1 + ϖ^a M_m(O_E)`
of `GL_m(E)`, as `1 + Y ↦ ψ(Tr_{E/F}(tr(β Y)))`; by
`AuxiliaryTransfer.trace_restrictionMatrixAlgHom` this is compatible with
restriction of scalars.

## Statements

* `AuxiliaryTransfer.trace_restrictionMatrixAlgHom`: for `A ∈ M_m(E)`,
  `tr(restrictionMatrixAlgHom b m A) = Tr_{E/F}(tr A)`.
* `IsIntegralBasis.trace_mem`: the trace of an integral element is integral;
  `IsIntegralBasis.integerTrace` is the trace `O_E → O_F`
  (`integerTrace_coe`), and it is `O_F`-linear (`integerTrace_mul`).
* `IsIntegralBasis.eq_sum`: an integral element is the combination of the
  basis with its integral coordinates.
* `IsIntegralBasis.exists_isUnit_integerTrace`: if the residue field of `E`
  has `q_F^d` elements, some integral element has unit trace;
  `IsIntegralBasis.exists_integerTrace_eq`: then the trace maps `O_E` onto
  `O_F`.
* `traceAddChar ψ = ψ ∘ Tr_{E/F}` (`traceAddChar_apply`).
* `IsIntegralBasis.traceAddChar_eq_one`: if `ϖ` is a uniformizer of both
  fields and `ψ` is trivial on `ϖ O_F`, then `ψ ∘ Tr` is trivial on `ϖ O_E`.
* `IsIntegralBasis.exists_traceAddChar_ne_one`: if the residue field of `E`
  has `q_F^d` elements and `ψ` is nontrivial on `O_F`, then `ψ ∘ Tr` is
  nontrivial on `O_E`.

## Proof

* The restriction of `A` has the matrices of multiplication by `A_{ii}` as
  diagonal blocks, so its trace is `Σ_i Tr_{E/F}(A_{ii})`
  (`Algebra.trace_eq_matrix_trace`). The trace of `x` is the trace of the
  matrix of multiplication by `x`, integral for integral `x`.
* *Residual trace.* Let `ρ : k_F → k_E` be induced by `O_F → O_E`. The
  residues `b̄_i` of the basis span `k_E` over `k_F`: an integral `x` is
  `Σ c_i b_i` with `c_i ∈ O_F`. As `k_E` has `q_F^d` elements, its dimension
  over `k_F` is `d`, so the `b̄_i` form a basis
  (`basisOfTopLeSpanOfCardEqFinrank`). Reducing `c b_j = Σ_i M_{ij} b_i`
  modulo the maximal ideal, the matrix of multiplication by `c̄` in this basis
  is the reduction of the matrix `M` of `c`, so the residual trace of `c̄` is
  the residue of `Tr_{E/F}(c)`. Finite fields are perfect, so `k_E/k_F` is
  separable and its trace is onto (`Algebra.trace_surjective`); a lift `c` of
  an element of residual trace `1` has unit trace. Multiplying by
  `c₀ Tr(c)⁻¹ ∈ O_F` gives trace `c₀`.
* *Additive character.* An element of `ϖ O_E` is `s ϖ` with `s ∈ O_E`, and
  `Tr(s ϖ) = ϖ Tr(s) ∈ ϖ O_F`. If `ψ(c₀) ≠ 1` with `c₀ ∈ O_F`, choose `c` with
  `Tr(c) = c₀`.
