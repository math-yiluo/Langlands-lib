# The Casimir operator of `𝔰𝔩_n`

This module defines the Casimir operator of `𝔰𝔩_n(𝕜)` for the trace form, as an instance of
`casimirOperator` from the module `Langlands.Representation.Archimedean.WignerLemma`, and
proves the three properties of its Casimir tensor that the rest of the argument uses:
symmetry, `𝔰𝔩_n`-invariance (the hypotheses `hsym` and `hinv` of Wigner's lemma in that
module) and invariance under conjugation by invertible matrices. All declarations are in
namespace `Langlands.Archimedean`.

## Setting and conventions

`𝕜` is a field of characteristic zero (a commutative ring for the first section) and `m` a
finite type with decidable equality, with `n = Fintype.card m` elements; the Lie algebras are
`𝔤𝔩_n(𝕜) = Matrix m m 𝕜` with the commutator bracket and its Lie subalgebra
`𝔰𝔩_n(𝕜) = LieAlgebra.SpecialLinear.sl m 𝕜` of trace-zero matrices. `E_{ij}` is the matrix
unit `Matrix.single i j 1`. Representations are Lie algebra homomorphisms
`π : 𝔰𝔩_n(𝕜) → End_𝕜(V)`.

## Mathematical background

On `𝔤𝔩_n` the trace form `B(X, Y) = tr(XY)` is nondegenerate, invariant and symmetric, and the
basis `(E_{ij})` has `B`-dual basis `(E_{ji})`; so `∑_{i,j} E_{ij} ⊗ E_{ji}` is the Casimir
tensor of `(𝔤𝔩_n, B)`. When `n` is invertible in `𝕜`, `𝔤𝔩_n = 𝔰𝔩_n ⊕ 𝕜·1` is a
`B`-orthogonal decomposition, `B(1, 1) = n`, and the Casimir tensor of `𝔤𝔩_n` is that of
`(𝔰𝔩_n, B|_{𝔰𝔩_n})` plus `(1 ⊗ 1)/n`. The projection
`P(X) = X - (tr X / n)·1` onto `𝔰𝔩_n` along `𝕜·1` kills `1` and is the identity on
`𝔰𝔩_n`, so

`(P ⊗ P)(∑_{i,j} E_{ij} ⊗ E_{ji}) = ∑_{i,j} P(E_{ij}) ⊗ P(E_{ji})`

is the Casimir tensor of `𝔰𝔩_n` for the trace form. The module works with this formula and
does not use the form `B` itself; the properties needed are proved directly. The Killing form
of `𝔰𝔩_n` is `2n` times the trace form, so the Casimir operator below is a nonzero multiple of
the Killing-form Casimir operator for `n ≥ 1`, and the two act by scalars on exactly the same
representations.

## Definitions

- `slConj g g' h`: for matrices `g, g'` with `h : g' * g = 1`, the linear map
  `Y ↦ g Y g'` from `𝔰𝔩_n` to itself (`val_slConj`). For `g` invertible with inverse `g'`
  this is the adjoint action `Ad(g)`.
- `slProjection 𝕜 m`: the linear map `P(X) = X - (tr X / n)·1` from `𝔤𝔩_n` to `𝔰𝔩_n`
  (`val_slProjection`). For `n = 0` the matrices are empty and `P` is `0`, which is still
  the identity on `𝔰𝔩_0 = 0`.
- `slCasimirLeft 𝕜 m` and `slCasimirRight 𝕜 m`: the families
  `(i, j) ↦ P(E_{ij})` and `(i, j) ↦ P(E_{ji})` over `m × m`.
- `slCasimir π`: the Casimir operator
  `Ω_π = ∑_{i,j} π(P(E_{ij})) π(P(E_{ji}))`, defined as
  `casimirOperator (slCasimirLeft 𝕜 m) (slCasimirRight 𝕜 m) π`.

## Results

Identities in `𝔤𝔩_n ⊗ 𝔤𝔩_n` (over a commutative ring):

- `mul_single_mul_apply`: `(x E_{ij} y)_{ab} = x_{ai} y_{jb}`.
- `sum_mul_single_mul_tmul`: for all matrices `x, y`,
  `∑_{i,j} x E_{ij} y ⊗ E_{ji} = ∑_{i,j} E_{ij} ⊗ y E_{ji} x`.
- `sum_lie_single_tmul_add`: `∑_{i,j} ([x, E_{ij}] ⊗ E_{ji} + E_{ij} ⊗ [x, E_{ji}]) = 0` for
  every matrix `x`.
- `sum_conj_single_tmul`: if `g' g = 1`, then
  `∑_{i,j} g E_{ij} g' ⊗ g E_{ji} g' = ∑_{i,j} E_{ij} ⊗ E_{ji}`.

The projection (over a field of characteristic zero):

- `trace_sub_trace_div_smul_one`: `tr(X - (tr X / n)·1) = 0`.
- `slProjection_val`: `P(X) = X` for `X ∈ 𝔰𝔩_n`.
- `lie_slProjection`: `[x, P(Y)] = P([x, Y])` for `x ∈ 𝔰𝔩_n` and `Y ∈ 𝔤𝔩_n`.
- `slConj_slProjection`: `g P(Y) g' = P(g Y g')` when `g' g = 1`.

The Casimir tensor and operator:

- `sum_slCasimir_tmul_symm`: the tensor is symmetric,
  `∑ P(E_{ij}) ⊗ P(E_{ji}) = ∑ P(E_{ji}) ⊗ P(E_{ij})`.
- `sum_slCasimir_lie_tmul`: the tensor is `𝔰𝔩_n`-invariant,
  `∑ ([x, P(E_{ij})] ⊗ P(E_{ji}) + P(E_{ij}) ⊗ [x, P(E_{ji})]) = 0` for `x ∈ 𝔰𝔩_n`.
- `sum_slConj_slCasimir_tmul`: the tensor is invariant under `slConj g g' h`.
- `slCasimir_commute`: `π(x) Ω_π = Ω_π π(x)` for every `x ∈ 𝔰𝔩_n`.
- `slCasimir_conj`: if `g' g = 1`, then
  `∑_{i,j} π(g P(E_{ij}) g') π(g P(E_{ji}) g') = Ω_π`.

## Proofs

**`sum_mul_single_mul_tmul`.** Both sides are mapped by the injective linear equivalence
`kroneckerLinearEquiv` from `𝔤𝔩_n ⊗ 𝔤𝔩_n` to matrices indexed by `m × m`, which sends
`A ⊗ B` to the Kronecker product. By `mul_single_mul_apply`, both images have entry
`x_{ad} y_{cb}` at `((a, c), (b, d))`.

**`sum_lie_single_tmul_add`.** Expand `[x, E] = xE - Ex`. The identity
`sum_mul_single_mul_tmul` with `(x, 1)` gives
`∑ x E_{ij} ⊗ E_{ji} = ∑ E_{ij} ⊗ E_{ji} x`, and with `(1, x)` gives
`∑ E_{ij} x ⊗ E_{ji} = ∑ E_{ij} ⊗ x E_{ji}`; the four resulting sums cancel in pairs.

**`sum_conj_single_tmul`.** Apply `1 ⊗ (Y ↦ g Y g')` to `sum_mul_single_mul_tmul` with
`(g, g')`; the right-hand side becomes `∑ E_{ij} ⊗ g g' E_{ji} g g'`, and `g g' = 1` follows
from `g' g = 1` for square matrices (`mul_eq_one_comm`).

**The projection.** `trace_sub_trace_div_smul_one` uses `tr 1 = n` and, for `n = 0`, that
every trace of an empty matrix is `0`. `lie_slProjection` uses that `tr [x, Y] = 0`, so
`P([x, Y]) = [x, Y]`, and that `[x, 1] = 0`. `slConj_slProjection` uses
`tr(g Y g') = tr(Y)` and `g 1 g' = 1`.

**The Casimir tensor.** Symmetry reindexes the sum by `(i, j) ↦ (j, i)`
(`Equiv.prodComm`). Invariance and conjugation invariance apply `P ⊗ P` to
`sum_lie_single_tmul_add` and to `sum_conj_single_tmul`, and move `P` past the bracket
(`lie_slProjection`, with `x ∈ 𝔰𝔩_n`) and past conjugation (`slConj_slProjection`).

**The Casimir operator.** `slCasimir_commute` is `casimirOperator_commute` of the module
`WignerLemma` applied to the invariance `sum_slCasimir_lie_tmul`. `slCasimir_conj` applies
`sum_bilinear_eq_of_sum_tmul_eq` of the same module to the bilinear map
`(u, u') ↦ π(u) π(u')` and the equality `sum_slConj_slCasimir_tmul`.
