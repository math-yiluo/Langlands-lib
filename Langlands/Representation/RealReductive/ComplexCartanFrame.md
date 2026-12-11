# Orthonormal frames of the Cartan decomposition of `𝔤𝔩_n(ℂ)`

Module: `Langlands.Representation.RealReductive.ComplexCartanFrame`, namespace
`Langlands.RealReductive.DiracGL`.

The real Lie algebra `𝔤₀ = 𝔤𝔩_n(ℂ)` of `GL_n(ℂ)` has the Cartan decomposition
`𝔤₀ = 𝔨₀ ⊕ 𝔭₀`, `𝔨₀ = 𝔲(n)` the skew-Hermitian and `𝔭₀` the Hermitian matrices. This module
provides the data needed to apply `Langlands.RealReductive.Dirac.DiracInequalityStatement` to it.

## Contents

* `traceForm`: the real bilinear form `B(X, Y) = Re tr(XY)`; `traceForm_symm`,
  `traceForm_invariant` (`B([X, Y], Z) = B(X, [Y, Z])`, from cyclicity of the trace).
* `pFrame`, `kFrame`, indexed by pairs `(a, b)`:
  `x_{aa} = E_aa`, `x_{ab} = (E_ab + E_ba)/√2` (`a < b`), `x_{ab} = i(E_ba - E_ab)/√2` (`a > b`)
  and `y_{aa} = iE_aa`, `y_{ab} = (E_ab - E_ba)/√2` (`a < b`), `y_{ab} = i(E_ab + E_ba)/√2`
  (`a > b`). `pFrame_conjTranspose` and `kFrame_conjTranspose` show they are Hermitian and
  skew-Hermitian. `traceForm_pFrame`, `traceForm_kFrame`, `traceForm_pFrame_kFrame` compute
  `B(x, x') = δ`, `B(y, y') = -δ`, `B(x, y) = 0` from the explicit entries (`pFrame_apply`,
  `kFrame_apply`, `trace_single_mul_single`).
* `linearIndependent_frame`, `span_frame`: the `2n²` matrices form a real basis (linear
  independence from the Gram matrix, spanning by dimension, `dim_ℝ 𝔤𝔩_n(ℂ) = 2n²`).
* `bracket_kFrame_kFrame`, `bracket_kFrame_pFrame`, `bracket_pFrame_pFrame`: the bracket
  relations of a Cartan decomposition. Brackets of (skew-)Hermitian matrices are
  (skew-)Hermitian by `lie_conjTranspose` (`[X, Y]ᴴ = [Yᴴ, Xᴴ]`); a skew-Hermitian matrix is
  `B`-orthogonal to every Hermitian one (`traceForm_eq_zero_of_skew_herm`); and a matrix
  `B`-orthogonal to the Hermitian frame lies in the span of the skew-Hermitian frame, and
  conversely (`mem_span_kFrame_of_orthogonal`, `mem_span_pFrame_of_orthogonal`, from the
  expansion in the basis `frame`).
* `pFrameFin`, `kFrameFin`: the frames indexed by `Fin (n * n)` through `finProdFinEquiv`;
  `isCartanFrame : Dirac.IsCartanFrame traceForm pFrameFin kFrameFin`.
* Complex expansions: `complex_expansion_p` (`∑_a tr(Z x_a) x_a = Z`) and
  `complex_expansion_k` (`∑_i tr(Z y_i) y_i = -Z`) for every complex matrix `Z`. They are
  proved by writing `Z = H + iK` with Hermitian `H = (Z + Zᴴ)/2`, `K = (Z - Zᴴ)/(2i)` and using
  the real expansions `herm_expansion`, `skew_expansion` (coefficients `frame_coeff`, real by
  `trace_real_of_herm`, `trace_real_of_skew`). Taking `Z = E_ji`, `pFrame_tensor` and
  `kFrame_tensor` give `∑_a (x_a)_ij (x_a)_kl = δ_jk δ_il` and its negative for `y`.
