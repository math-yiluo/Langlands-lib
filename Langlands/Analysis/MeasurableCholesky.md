# Measurable realization of fields of positive semidefinite kernels in `ℓ²(ℕ)`

Module `Langlands.Analysis.MeasurableCholesky` shows that a measurable family `z ↦ K z` of
positive semidefinite kernels `K z : ℕ → ℕ → ℂ` (each a `PositiveKernel ℕ` of
`Langlands.Analysis.PositiveKernelHilbert`) is the Gram matrix family of strongly measurable
families of vectors in the single fixed Hilbert space `ℓ²(ℕ)` (Mathlib's
`lp (fun _ : ℕ => ℂ) 2`):

> if `z ↦ K z i j` is measurable for all `i j`, there are `e : Z → ℕ → ℓ²(ℕ)` with every
> `z ↦ e z n` strongly measurable and `⟪e z i, e z j⟫ = K z i j` for all `z i j`
> (`exists_stronglyMeasurable_lp_inner_eq`).

The vectors are the rows of the lower-triangular Cholesky factor of `K z`, given by an explicit
recursion in the entries of `K z`.

## Source

This is the measurable Gram–Schmidt argument of the theory of measurable fields of Hilbert
spaces: G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015,
Proposition 7.19 (printed pp. 239–240, PDF pp. 252–253 of the file of
`folland-2015-abstract-harmonic-analysis-second`). Folland first selects, on the pieces of a
measurable partition, a maximal linearly independent subsequence of the spanning fields and then
applies Gram–Schmidt pointwise; the coefficients are continuous functions of the inner products,
hence measurable. The module avoids the partition: Mathlib's `gramSchmidtNormed` assigns the zero
vector to an index whose vector lies in the span of the earlier ones, and the corresponding
Cholesky formula divides by zero, which Lean evaluates to zero. Hence one recursion formula,
built from the kernel entries by subtraction, multiplication, conjugation, real part, square
root and division, holds at every parameter, and measurability follows by induction on the
column.

Fields of Hilbert spaces whose inner products vary measurably with a parameter occur, for
example, in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §II.3,
p. 649, where measurable functions `Φ_p` on the parameter spaces `Z(p)` are integrated against
parameter-dependent inner products. This module proves only the general realization result
above and does not treat that construction.

## Declarations

| Declaration | Content |
| --- | --- |
| `choleskyColumn K k n` | for any complex kernel `K`, the coefficient `L n k` in row `n`, column `k`: `(K k n - ∑_{j<k} conj (L k j) * L n j) / √(Re (K k k) - ∑_{j<k} ‖L k j‖²)`, defined by well-founded recursion on `k` (division by zero gives zero) |
| `choleskyColumn_eq` | the same recursion with sums over `Finset.range k` |
| `eq_sum_inner_gramSchmidtNormed_smul` | `v n = ∑_{k ≤ n} ⟪ê k, v n⟫ • ê k`, where `ê = gramSchmidtNormed ℂ v` |
| `inner_gramSchmidtNormed_eq_zero_of_lt` | `⟪ê k, v n⟫ = 0` for `n < k` |
| `inner_eq_sum_inner_gramSchmidtNormed` | `⟪v i, v j⟫ = ∑_{k<N} conj ⟪ê k, v i⟫ * ⟪ê k, v j⟫` whenever `j < N` |
| `inner_gramSchmidtNormed_eq` | the coefficients `⟪ê k, v n⟫` satisfy the Cholesky recursion for the Gram matrix `⟪v i, v j⟫` |
| `choleskyColumn_eq_inner` | if `K i j = ⟪v i, v j⟫` for all `i j`, then `choleskyColumn K k n = ⟪ê k, v n⟫` |
| `choleskyColumn_eq_zero_of_lt` | for `K : PositiveKernel ℕ`, `choleskyColumn K k n = 0` when `n < k` (lower triangularity) |
| `eq_sum_choleskyColumn` | for `K : PositiveKernel ℕ`, `K i j = ∑_{k<N} conj (L i k) * L j k` whenever `j < N`, that is `K = conj(L) Lᵀ` for the row-indexed matrix `L` (Cholesky factorization) |
| `choleskyVector K n` | the truncated row `∑_{k ≤ n} L n k • δ_k` as an element of `ℓ²(ℕ)` (`lp.single`); for a positive semidefinite kernel it is the whole row `n` of `L` |
| `choleskyVector_eq_sum` | for a positive semidefinite kernel, the row is also the sum over `range N` for any `N > n` |
| `inner_choleskyVector` | for `K : PositiveKernel ℕ`, `⟪choleskyVector K i, choleskyVector K j⟫ = K i j` |
| `measurable_choleskyColumn` | if every `z ↦ K z i j` is measurable, so is every `z ↦ choleskyColumn (K z) k n` (for arbitrary kernels `K z : ℕ → ℕ → ℂ`) |
| `stronglyMeasurable_choleskyVector` | under the same hypothesis, every `z ↦ choleskyVector (K z) n` is strongly measurable |
| `exists_stronglyMeasurable_lp_inner_eq` | the realization statement quoted above |

## Proof

*Gram–Schmidt.* Mathlib's `gramSchmidt_def''` writes `v n` as `gramSchmidt ℂ v n` plus its
projections onto the earlier Gram–Schmidt vectors; each projection is rewritten as
`⟪ê i, v n⟫ • ê i`, and `gramSchmidt ℂ v n = ⟪ê n, v n⟫ • ê n` because
`⟪gramSchmidt ℂ v n, v n⟫ = ‖gramSchmidt ℂ v n‖²` by orthogonality (`gramSchmidt_orthogonal`).
This gives `eq_sum_inner_gramSchmidtNormed_smul`; `gramSchmidt_inv_triangular` gives the
vanishing above the diagonal, and expanding `v j` in `⟪v i, v j⟫` gives the Gram identity
`inner_eq_sum_inner_gramSchmidtNormed`.

*The recursion.* With `g = gramSchmidt ℂ v k = v k - ∑_{j<k} ⟪ê j, v k⟫ • ê j`, one has
`⟪g, v n⟫ = ⟪v k, v n⟫ - ∑_{j<k} conj ⟪ê j, v k⟫ * ⟪ê j, v n⟫` and, taking real parts at
`n = k`, `‖g‖² = Re ⟪v k, v k⟫ - ∑_{j<k} ‖⟪ê j, v k⟫‖²`. Since `ê k = ‖g‖⁻¹ • g`, the
coefficient `⟪ê k, v n⟫` is `⟪g, v n⟫ / ‖g‖`, which is the Cholesky recursion
(`inner_gramSchmidtNormed_eq`); this holds also when `g = 0`, both sides being zero. Strong
induction on `k` then identifies `choleskyColumn K k n` with `⟪ê k, v n⟫` for any vectors with
Gram matrix `K` (`choleskyColumn_eq_inner`).

*Positive semidefinite kernels.* For `K : PositiveKernel ℕ`, the vectors `K.vec n` of the
Hilbert space `K.Space` have Gram matrix `K` (`PositiveKernel.inner_vec_vec`), so the two
previous paragraphs give lower triangularity and the factorization `eq_sum_choleskyColumn`. In
`ℓ²(ℕ)`, `⟪∑_k a k • δ_k, ∑_l b l • δ_l⟫ = ∑_k conj (a k) * b k` over a common finite range
(`lp.inner_single_left`), which together with the factorization gives `inner_choleskyVector`.
The identity uses positive semidefiniteness only through the existence of the vectors
`K.vec n`; for an arbitrary kernel the recursion is still defined but need not factor `K`.

*Measurability.* `measurable_choleskyColumn` is proved by strong induction on the column from
`choleskyColumn_eq`, using that sums, products, complex conjugation, real parts, norms, powers,
`Real.sqrt`, the inclusion `ℝ → ℂ` and division on `ℂ` are measurable. Each row is a finite
sum of the strongly measurable maps `z ↦ L n k (z) • δ_k`
(`StronglyMeasurable.smul_const`, `Finset.stronglyMeasurable_fun_sum`).
