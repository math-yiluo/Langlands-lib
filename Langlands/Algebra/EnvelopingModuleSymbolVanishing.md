# Vanishing of symbols on the associated graded of an enveloping module

Let `L` be a Lie algebra over a field `k` and let `ρ : U(L) → End_k(V)` be a representation of
its enveloping algebra. A subspace `W ⊆ V` gives the filtration `F_n = U_n(L) W`
(`moduleFiltration`). The symmetric algebra `S(L)` acts on the associated graded module through
`moduleSymmetricAction` (module `EnvelopingModuleSymbolAction`): a symbol of degree `m` acts by
the shift of degree `m` induced by any lift of degree at most `m`. This module proves two ways in
which a symbol acts by zero.

## Main results

- `generator_mem_moduleFiltration_of_stable`: if `x ∈ L` maps `W` into `W`, then `x` maps every
  piece `F_n` into itself. The proof is by induction on the spanning products `x₁ ⋯ x_n w`: the
  commutator `[x, x₁]` has degree one, so `x x₁ ⋯ x_n w ∈ F_n`.
- `moduleSymmetricAction_ι_eq_zero_of_stable`: for such an `x`, the degree-one symbol `ι(x)` acts
  by zero on the associated graded. It induces the shift `F_n → F_{n+1}/F_n`, and the image of
  `F_n` lies in `F_n`.
- `matrix_pow_mem_degreeFiltration`: for a `d × d` matrix `A` with entries in `L`, the entries of
  `(A ↦ U(L))^m` have degree at most `m`.
- `moduleSymmetricAction_matrix_pow`: the entry `(A_S^m)_{pq}` of the `m`-th power of the matrix
  `A` viewed in `S(L)` acts by the shift of degree `m` induced by the entry `(A^m)_{pq}` of the
  matrix viewed in `U(L)`. The proof is by induction on `m`, multiplying out one factor of the
  matrix power.
- `moduleSymmetricAction_trace_pow_eq_zero`: if the trace `tr(A^m)` in `U(L)` acts on `V` by a
  scalar and `m ≥ 1`, then `tr(A_S^m)` acts by zero on the associated graded. Summing the
  previous identity over the diagonal, `tr(A_S^m)` acts by the shift of degree `m` induced by a
  scalar, which maps `F_n` into `F_n ⊆ F_{n+m-1}`.

These facts are used in `CentralCharacterAdmissibilityProof`: there `W` is a finite-dimensional
`K`-stable generating subspace of a `(𝔤_ℂ, K)`-module. So `𝔨` acts by zero on the associated
graded. The trace powers `tr(Ω^m)` of `TracePowerCentralElements` are central and act by scalars,
so their symbols act by zero as well.
