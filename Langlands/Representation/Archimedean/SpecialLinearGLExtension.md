# The `𝔤𝔩_n` extension of a representation of `𝔰𝔩_n(ℂ)` of regular highest weight

This module passes from a representation `σ : 𝔰𝔩_n(ℂ) → End_ℂ(F)`, as it appears in
`SpecialUnitaryRegularHarmonicStatement`, to a family of operators `e_{ij}` with the
commutation relations of the matrix units of `𝔤𝔩_n` (`IsGLFamily`, module
`GLMatrixUnitFamily`). The later modules work only with such families and integer weights. All
declarations are in namespace `Langlands.Archimedean`.

## Matrix units of `𝔰𝔩_n`

`slMatrixUnit n i j` (defined in `SpecialUnitaryRegularHarmonicStatement`) is the projection
`slProjection` of the matrix unit `E_{ij}` onto the trace-zero matrices.

- `val_slMatrixUnit`: as a matrix it is `E_{ij} - (δ_{ij} / n) 1`; `val_slMatrixUnit_of_ne`: it
  is `E_{ij}` for `i ≠ j`; `slMatrixUnit_apply` gives its entries.
- `GLReynolds.single_mul_single_one`: `E_{ij} E_{kl} = δ_{jk} E_{il}`.
- `lie_slMatrixUnit`: `[P(E_{ij}), P(E_{kl})] = δ_{jk} P(E_{il}) - δ_{li} P(E_{kj})`, the
  relations of the matrix units (the scalar parts commute with everything).
- `conjTranspose_slMatrixUnit`: `P(E_{ij})ᴴ = P(E_{ji})`.
- `eq_sum_smul_slMatrixUnit`: every `X ∈ 𝔰𝔩_n(ℂ)` is `∑_{i,j} X_{ij} P(E_{ij})` (the scalar
  parts cancel since `X` has trace zero).

## The extension

- `glExtension σ c i j = σ(P(E_{ij})) + δ_{ij} c · 1`: the representation `σ` extended to
  `𝔤𝔩_n(ℂ) = 𝔰𝔩_n(ℂ) ⊕ ℂ 1` by letting the identity matrix act by `n c`.
  `glExtension_of_ne`: for `i ≠ j` it is `σ(E_{ij})`.
- `isGLFamily_glExtension`: the extension satisfies the `𝔤𝔩_n` relations, from
  `lie_slMatrixUnit` and the fact that `σ` is a Lie algebra homomorphism.
- `sum_smul_glExtension`: `σ(X) = ∑_{i,j} X_{ij} e_{ij}` for every `X ∈ 𝔰𝔩_n(ℂ)`.

## The highest weight vector

`mem_hwSpace_glExtension`: a vector `v` with the two properties in the definition of
`HasRegularHighestWeight` for the weight `μ` (killed by the strictly upper triangular matrices,
and a trace-zero diagonal matrix `diag(x)` acts by `∑ μ_k x_k`) is a highest weight vector of
weight `μ` for `glExtension σ c`, `c = (∑ μ) / n`, and the block `univ`: `e_{kk} v = μ_k v`
(the diagonal matrix `E_{kk} - 1/n` acts by `μ_k - (∑ μ)/n`), and `e_{ij} v = 0` for `i < j`.

## Unitarity

Assume `F` is a complex inner product space on which every skew-Hermitian `X ∈ 𝔰𝔩_n(ℂ)` acts by a
skew-adjoint operator (an inner product as in the conclusion of
`SpecialLinearUnitaryTrickStatement`).

- `inner_apply_eq_of_conjTranspose`: then `⟪σ(X) u, w⟫ = ⟪u, σ(Xᴴ) w⟫` for every `X`. Write
  `X = (X - Xᴴ)/2 + i · (-i (X + Xᴴ)/2)` with both brackets skew-Hermitian.
- `isUnitaryFamily_glExtension`: for real `c` (`conj c = c`), `e_{ij}^* = e_{ji}`
  (`IsUnitaryFamily`).

## Irreducible representations of regular highest weight

- `lowerSpan_hwSpace_eq_top`: if `σ` is irreducible and `hwSpace univ (glExtension σ c) μ`
  contains a nonzero vector, its lowering closure is all of `F`. By `apply_mem_lowerSpan` and
  `hwSpace_stable` the closure is stable under every `e_{ij}`, hence under every `σ(X)` by
  `sum_smul_glExtension`; it is nonzero.
- `blockCasimir_univ_glExtension`: under the same hypotheses, with highest weight `l`, the
  Casimir element `∑_{i,j} e_{ij} e_{ji}` of the extension is the scalar `blockValue univ l`.
  It commutes with every `e_{ij}` (`IsGLFamily.commute_blockCasimir`) and acts on the highest
  weight vectors by `blockValue univ l`
  (`IsGLFamily.blockCasimir_univ_apply_of_mem_hwSpace`), so its kernel after subtracting this
  scalar is a lowering-stable subspace containing them (`lowerSpan_le`).
- `exists_isRegularWeightFamily`: if `σ` is irreducible, `HasRegularHighestWeight n σ` holds
  with weight `μ`, and the skew-Hermitian matrices act skew-adjointly, then for
  `c = (∑ μ) / n` the extension is a regular weight family of highest weight `μ`
  (`IsRegularWeightFamily (glExtension σ c) μ`, module `SpecialLinearRegularWeights`). The
  extension satisfies the `𝔤𝔩_n` relations and is unitary because `c` is real. Regularity makes
  `μ` strictly decreasing. The integer weight spaces dominated by `μ` span `F` by
  `lowerSpan_hwSpace_eq_top` and `IsGLFamily.lowerSpan_le_wtDom`. The Casimir acts by
  `blockValue univ μ` by `blockCasimir_univ_glExtension`.
