# Approximation of unitary profiles by compact-finite profiles

A smooth vector of a principal series of `GL_n(ℂ)` is determined by its restriction to the unitary
group `U(n)`, its *profile*. This module supplies three facts about left convolution on `U(n)`,

`leftConvolution μ w u x = ∫ w(k) u(k⁻¹ x) dμ(k)`

(the operator `Langlands.Archimedean.UnitaryFinitePolynomial.leftConvolution` of the module
`UnitaryConvolutionDegree`), with a polynomial kernel `w` and a probability measure `μ`. Together
they give the familiar approximation of a smooth vector by `U(n)`-finite vectors through an
approximate identity of central functions on the compact group. The proofs are direct; no
statement is quoted from the literature.

## Compact-finite profiles

`isCompactProfile_leftConvolution`: let `w` be a continuous function of polynomial degree at most
`N` in the matrix entries (`continuousDegree n N`), such that left convolution by `w` is also the
right average `∫ w(k) u(x k) dμ(k)` (this holds for the central kernels of
`UnitaryNormalizedPeaks`). If a continuous profile `Φ` has the torus covariance
`Φ(t k) = ∏ᵢ tᵢ^{lᵢ} Φ(k)` for the diagonal phase matrices `t`, then the convolution `w * Φ` is an
`IsCompactProfile l`: it is continuous, its right translates span a finite-dimensional space (they
lie in the space `degreeLE n N` of polynomial functions of degree at most `N`), and it keeps the
torus covariance, by the right-average form of the convolution.

## Right derivatives of left convolutions

`unitaryExpCurve hX t` is the unitary matrix `exp(tX)` for a skew-Hermitian `X`, and
`toUnits_mul_unitaryExpCurve` identifies `κ · exp(tX)` in `U(n)` and in `GL_n(ℂ)`.
`exists_bound_unitary` bounds a continuous function on `GL_n(ℂ)` uniformly on `U(n)`.

`rightDerivative_eq_integral`: let `H` and `f` be smooth functions on `GL_n(ℂ)` with
`f(κ) = ∫ w(k) H(k⁻¹ κ) dμ(k)` for every `κ ∈ U(n)`, where `μ` is a finite measure on `U(n)`. For
a skew-Hermitian `X`, the right derivative `R_X f(κ) = d/dt f(κ exp(tX))|_{t=0}` satisfies
`R_X f(κ) = ∫ w(k) (R_X H)(k⁻¹ κ) dμ(k)` on `U(n)`. Since `exp(tX)` is unitary, the curve
`t ↦ κ exp(tX)` stays in `U(n)`, where the hypothesis rewrites `f` as an integral; the derivative
is taken under the integral sign by `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, with the
uniform bound `‖w‖ · sup_{U(n)} |R_X H|`.

`iteratedRightDerivative_eq_integral`: the same identity holds for the iterated right derivative
along any word of skew-Hermitian matrices, by induction on the word.

## Convergence to the identity

`exists_delta_right_sub`: a continuous function `u` on the compact group `U(n)` is uniformly
continuous for right translations: for `ε > 0` there is `δ > 0` with `|u(x k) − u(x)| < ε`
whenever `‖k − 1‖ < δ` (operator norm).

`norm_leftConvolution_sub_le`: let `w` be real, nonnegative, of mass `1` for the probability
measure `μ`, with first moment `∫ ‖k − 1‖ w(k) dμ(k) ≤ B`, and let left convolution by `w` equal
the right average. If `u` has the modulus of continuity `(ε, δ)` above, then
`‖w * u − u‖_∞ ≤ ε + (2‖u‖_∞/δ) · B`. The proof splits `U(n)` according to `‖k − 1‖ < δ`; on the
complement, `|u(x k) − u(x)| ≤ 2‖u‖_∞ ≤ (2‖u‖_∞/δ)‖k − 1‖`.

`tendsto_leftConvolution`: if a sequence of such kernels `w_t` has first moments at most
`C/(t + 1)`, then `w_t * u → u` uniformly on `U(n)` for every continuous `u`. For `n > 0`, the
normalized peaks of `UnitaryNormalizedPeaks`, taken at the index `t + 1`, satisfy these
hypotheses.
