# Induction in stages for archimedean block induction: smoothness

This file, in the namespace `Langlands.NormalizedIntertwining.Archimedean.Stages`, proves that
the induced map `stageMap C z L` of `StageInduction.lean` produces smooth functions on
`GL_N(F)`, `F = ℝ` or `ℂ` (any `RCLike` field), under finiteness hypotheses that hold for
`K`-finite functions. Smoothness on `GL_N(F)` is the Library's
`ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞`, `GL_N(F)` being an open subset of the real vector
space of matrices.

## Matrix calculus

- `contDiff_matrix_entry`, `contDiff_matrix_det`: matrix entries and the determinant are smooth
  functions of a matrix over `F` (as a real vector space).
- `contDiffAt_ofReal_cpow`: `y ↦ f(y)^c` is smooth at `y` for `f` real-valued, smooth and
  positive at `y`, `c ∈ ℂ` (written as `exp(c log f(y))`).
- `contDiffAt_detAbs_cpow`, `contMDiff_detAbs_cpow`: `y ↦ |det y|_F^c`, with the normalized
  absolute value `|x|_F = ‖x‖^{[F:ℝ]}`, is smooth at invertible matrices, and the character
  `g ↦ |det g|_F^c` of `GL_n(F)` is smooth.

## Smooth functions on a block Levi

For a block shape `C` with block sizes `n_1, …, n_c` the block Levi is
`M_C = ∏_i GL_{n_i}(F)` (the Library's `C.Levi F`).

- `diagBlock C i y` is the `i`-th diagonal block of an `N × N` matrix `y`; it is linear, so
  smooth (`contDiff_diagBlock`). For `q` in the upper block parabolic it is the `i`-th block of
  the Levi component of `q` (`diagBlock_parabolic`).
- `leviOpen C` is the open set (`isOpen_leviOpen`) of matrices all of whose diagonal blocks are
  invertible; it contains the upper block parabolic (`parabolic_mem_leviOpen`).
- `leviExtension C H` extends a function `H` on `M_C` to matrices: on `leviOpen C` it is `H`
  evaluated at the tuple of diagonal blocks, elsewhere `0` (`leviExtension_of_mem`). On the
  parabolic it is `H` of the Levi component (`leviExtension_parabolic`).
- `IsLeviSmooth C H` is the smoothness notion used here: `leviExtension C H` is smooth on
  `leviOpen C`. It is closed under sums, products and scalar multiples and contains `0`
  (`IsLeviSmooth.add`, `IsLeviSmooth.mul`, `IsLeviSmooth.smul`, `isLeviSmooth_zero`).
- `isLeviSmooth_prod`: `m ↦ ∏_i h_i(m_i)` is smooth when each `h_i` is smooth on
  `GL_{n_i}(F)`. Consequently the inducing character `χ_{C,z}` is smooth
  (`isLeviSmooth_inducingCharacter`), every function in the Library's tensor product
  `leviProduct π` of blocks `π_i` is smooth (`isLeviSmooth_of_mem_leviProduct`, since the
  functions of a block are smooth), and so is `m ↦ χ_{C,z}(m) H(m)` for `H ∈ leviProduct π`
  (`isLeviSmooth_inducingCharacter_mul`).

## Smoothness of the induced map

`contMDiff_stageMap`: let `f` be a smooth function on `GL_N(F)` with
`IsSliceEquivariant C z L f`, let `W` be a finite-dimensional space of functions on `M_C`
containing the slices `slice C z f κ` at all unitary `κ`, and assume
`m ↦ χ_{C,z}(m) L(w)(m)` is `IsLeviSmooth` for every `w ∈ W`. Then `stageMap C z L f` is
smooth.

Proof. The Library's `exists_interp` gives points `x_k ∈ M_C` and functions `u_k ∈ W` with
`w = Σ_k w(x_k) u_k` for all `w ∈ W`. Near a point `g₀`, the smooth local Iwasawa
factorization `y = p(y) κ(y)` (`exists_local_iwasawa`, `p` upper triangular, `κ` unitary,
both smooth at `g₀`) and `stageMap_apply` give, for `g` near `g₀`, with `q = p(g)` in the
parabolic and `κ = κ(g)` unitary,

`stageMap C z L f (g) = χ_{C,z}(m_q) L(slice C z f κ)(m_q)
  = Σ_k χ_{C,z}(x_k)⁻¹ f(ι(x_k) κ(g)) · (χ_{C,z} · L(u_k))(m_{p(g)})`.

The right side is the restriction to `GL_N(F)` of the matrix function
`y ↦ Σ_k χ_{C,z}(x_k)⁻¹ f̃(ι(x_k) κ(y)) · leviExtension C (χ_{C,z} · L(u_k)) (p(y))`, with
`f̃` the extension of `f` by zero off the invertible matrices (the Library's
`unitsExtension`), which is smooth at `g₀` because `ι(x_k) κ(g₀)` is invertible and
`p(g₀) ∈ leviOpen C`.
