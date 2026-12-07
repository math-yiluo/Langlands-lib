# Holomorphic coordinates on `GL_2(ℝ)`

This module proves a vanishing criterion for smooth functions on `GL_2(ℝ)` along the orbit of the upper triangular group through the identity. It is used to compare two realizations of a lowest weight vector of a discrete series representation.

## Coordinates

For `z = x + iy` with `y ≠ 0`, `iw z` is the matrix `[[y, -x], [0, 1]]`, and `iw z = 1` when `y = 0`. The matrix units are `E₁₁ = e11` and `E₁₂ = e12`. The map `z ↦ iwMat z` is affine and real-linear in `(x, y)` up to a constant, with derivative `iwLin v = Im v · E₁₁ - Re v · E₁₂`. At a point with `y ≠ 0` this equals `iwMat z · X_v` with `X_v = y⁻¹ (Im v · E₁₁ - Re v · E₁₂)`.

For a smooth function `ψ` on `GL_2(ℝ)`, `hasFDerivAt_coord` computes the real derivative of `z ↦ ψ(iw z)` at `z`:

`v ↦ y⁻¹ (Im v · R(E₁₁) ψ(iw z) - Re v · R(E₁₂) ψ(iw z))`,

where `R(X)` is the right derivative `rightDerivative (matrixModel ℝ 2) X`. The proof composes the derivative of the extension of `ψ` to all matrices (`unitsExtension`) with `iwLin` and uses `rightDerivative_eq_fderiv`.

## The Cauchy–Riemann condition

`IsHoloEigen μ ψ` says that `2 R(E₁₁) ψ + 2i R(E₁₂) ψ = μ ψ` at every point of `GL_2(ℝ)`. The weighted coordinate is

`holoCoord μ ψ z = (Im z)^{-μ/2} ψ(iw z)`

with the principal complex power of the positive real number `Im z`.

* `hasDerivAt_holoCoord`: if `ψ` is smooth and `IsHoloEigen μ ψ`, then at every `z` with `Im z > 0` the function `holoCoord μ ψ` has complex derivative `-holoCoord (μ + 2) (R(E₁₂) ψ) z`. The real derivative of the product is computed by the product rule. Under the condition its value at `v` is `v` times its value at `1`, so it is the restriction of a complex-linear map (`hasFDerivAt_of_restrictScalars`).
* `isHoloEigen_rightDerivative`: if `IsHoloEigen μ ψ`, then `IsHoloEigen (μ + 2) (R(E₁₂) ψ)`. This follows from `[E₁₁, E₁₂] = E₁₂` and the commutator rule `R(X) R(Y) - R(Y) R(X) = R(XY - YX)` of the Library (`rightDerivative_commutator`), with linearity of the right derivative.
* `iteratedDeriv_holoCoord`: by induction, on the upper half plane the `n`-th complex derivative of `holoCoord μ ψ` is `(-1)^n holoCoord (μ + 2n) (R(E₁₂)^n ψ)`. Here `iterE12 ψ n = R(E₁₂)^n ψ`.
* `differentiableOn_holoCoord`: `holoCoord μ ψ` is complex differentiable on the upper half plane `upperHalf`.

## Vanishing

`eq_zero_of_iterE12_one`: let `ψ` be smooth with `IsHoloEigen μ ψ`, and suppose that `(R(E₁₂)^n ψ)(1) = 0` for every `n`. Then `ψ(iw z) = 0` for every `z` with `Im z > 0`.

Since `iw i = 1` (`iw_I`), the `n`-th derivative of `holoCoord μ ψ` at `i` is `(-1)^n (R(E₁₂)^n ψ)(1) = 0`. The open disk of radius `1` about `i` lies in the upper half plane. On this disk the function is the sum of its Taylor series at `i` (`Complex.hasSum_taylorSeries_on_ball`), so it vanishes there. The upper half plane is convex, hence connected, and the function is analytic on it. The identity theorem (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`) makes it vanish on the whole half plane. The factor `(Im z)^{-μ/2}` is nonzero, which gives `ψ(iw z) = 0`.

The orbit `{iw z : Im z > 0}` consists of the matrices `[[y, x], [0, 1]]` with `y > 0`. Together with the center and `O(2)` it covers `GL_2(ℝ)` by the Iwasawa decomposition. The criterion is the analytic input for the uniqueness of a lowest weight vector with prescribed derivatives at the identity. Classically, it says that a holomorphic function on the upper half plane is determined by its Taylor coefficients at `i`. Here those coefficients are values at the identity of iterated right derivatives.
