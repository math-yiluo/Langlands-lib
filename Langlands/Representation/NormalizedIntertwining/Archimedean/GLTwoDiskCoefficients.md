# Polynomially bounded disk coefficients of a holomorphic vector of `GL_2(ℝ)`

Let `ψ` be a smooth function on `GL_2(ℝ)` that satisfies the Cauchy–Riemann condition `IsHoloEigen μ ψ`, that is `2 R(E₁₁) ψ + 2i R(E₁₂) ψ = μ ψ`, and that has moderate growth `‖ψ(g)‖ ≤ C · unitHeight(g)^N`. Here `unitHeight g = max(1, ‖g‖, ‖g⁻¹‖)` is taken for the row-sum operator norm on real `2 × 2` matrices. The module `GLTwoHolomorphicCoordinate` shows that `holoCoord μ ψ z = (Im z)^{-μ/2} ψ(iw z)` is holomorphic on the upper half plane, where `iw z = [[Im z, -Re z], [0, 1]]`. This module moves that function to the unit disk and shows that its Taylor coefficients, after multiplication by `(1 + w)^{-k}`, grow at most polynomially. The argument is the standard Cauchy estimate on circles of radius `1 - 1/(j+2)`. A moderate-growth bound on `GL_2(ℝ)` gives a bound polynomial in `(1 - |w|)^{-1}` near the boundary of the disk, and the estimate turns that into a polynomial bound on the coefficients.

## The Cayley map

- `cayley w = i(1 - w)/(1 + w)` and `cayleyInv z = (1 + iz)/(1 - iz)`.
- `cayley_im`: `Im(cayley w) = (1 - |w|²)/|1 + w|²`.
- `cayley_im_bounds`: for `|w| < 1` and `δ = 1 - |w|`, `δ/4 ≤ Im(cayley w) ≤ 2/δ`, using `δ ≤ |1 + w| ≤ 2`. In particular `cayley_im_pos`.
- `norm_cayley_le`: `|cayley w| ≤ 2/δ`.
- `cayleyInv_cayley` (for `1 + w ≠ 0`) and `cayley_cayleyInv` (for `Im z > 0`): the two maps are mutually inverse.
- `norm_cayleyInv_lt`: `|cayleyInv z| < 1` when `Im z > 0`, because `|1 + iz|² - |1 - iz|² = -4 Im z`.
- `one_add_cayleyInv`: `1 + cayleyInv z = 2/(1 - iz)`.

## The height of `iw z`

- `matrix_norm_le_sum`: the row-sum operator norm of a real `2 × 2` matrix is at most the sum of the absolute values of its entries.
- `norm_iwMat_le`, `norm_iwInvMat_le`, `coe_iw_inv`: for `y = Im z > 0`, `‖iw z‖ ≤ 1 + |z| + y` and `‖(iw z)⁻¹‖ ≤ 1 + (1 + |z|)/y`, since `(iw z)⁻¹ = [[1/y, Re z/y], [0, 1]]`.
- `unitHeight_iw_le`: `unitHeight(iw z) ≤ (1 + |z| + y)(1 + 1/y)`.
- `unitHeight_iw_cayley_le`: for `|w| < 1`, `unitHeight(iw(cayley w)) ≤ 25 (1 - |w|)^{-2}`, from the bounds on the Cayley map.

## Powers of the imaginary part

`norm_ofReal_cpow_le`: if `A ≥ 1` and `A⁻¹ ≤ y ≤ A`, then `|y^s| = y^{Re s} ≤ A^m` with `m = ⌈|Re s|⌉`. On the disk this is applied with `y = Im(cayley w)` and `A = 4/(1 - |w|)`.

## The disk function

- `diskFun μ ψ k w = holoCoord μ ψ (cayley w) · (1 + w)^{-k}`.
- `differentiableOn_diskFun`: this function is complex differentiable on the open unit disk. The Cayley map is holomorphic there and sends the disk into the upper half plane, where `holoCoord μ ψ` is holomorphic.
- `nonneg_of_growth`: the constant `C` of a moderate-growth bound is nonnegative (evaluate at `g = 1`).
- `norm_diskFun_le`: for `|w| < 1`,
  `|diskFun μ ψ k w| ≤ 4^m C 25^N (1 - |w|)^{-(m + 2N + k)}` with `m = ⌈|Re(-μ/2)|⌉`. This multiplies the bound on `(Im z)^{-μ/2}`, the moderate-growth bound combined with `unitHeight_iw_cayley_le`, and `|1 + w|^{-1} ≤ (1 - |w|)^{-1}`.

## Taylor coefficients

`exists_diskCoefficients`: under the hypotheses above, for every `k ∈ ℕ` there are coefficients `c : ℕ → ℂ` and constants `K`, `q` with `|c_j| ≤ K (1 + j)^q` for all `j`, such that for every `z` with `Im z > 0`

`∑_j c_j w^j = (Im z)^{-μ/2} ψ(iw z) (1 + w)^{-k}`,  with `w = cayleyInv z`,

as a `HasSum` statement.

The coefficients are the Taylor coefficients `c_j = F^{(j)}(0)/j!` of `F = diskFun μ ψ k` at `0`. The expansion is Mathlib's `Complex.hasSum_taylorSeries_on_ball` at the point `cayleyInv z` of the disk, together with `cayley_cayleyInv`. For the bound, take `R = 1 - 1/(j + 2)`. On the circle of radius `R`, `norm_diskFun_le` gives `|F| ≤ K₀ (j + 2)^{q₀}` with `K₀ = 4^m C 25^N` and `q₀ = m + 2N + k`. Cauchy's estimate `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` then gives `|c_j| ≤ K₀ (j + 2)^{q₀} / R^j`. Bernoulli's inequality gives `R^j ≥ 1 - j/(j + 2) = 2/(j + 2)`. Hence `|c_j| ≤ K₀ (j + 2)^{q₀ + 1}/2 ≤ K₀ 2^{q₀ + 1} (1 + j)^{q₀ + 1}`, so one may take `K = K₀ 2^{q₀+1}` and `q = q₀ + 1`.
