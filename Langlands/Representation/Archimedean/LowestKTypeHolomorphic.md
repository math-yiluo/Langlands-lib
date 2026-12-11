# Holomorphy of the minor monomial

Module: `Langlands.Representation.Archimedean.LowestKTypeHolomorphic`, namespace
`Langlands.Archimedean.LowestKType`.

Notation (from `ComplexLowestKTypeMultOne` and `ComplexMinorMonomialCalculus`):
`minor j g = Δ_{j+1}(g)` is the minor of `g` on the bottom `j + 1` rows and the first `j + 1`
columns. The minor monomial is `minorMonomial c d g = det(g)^d ∏_j Δ_{j+1}(g)^{c_j}`, for
`c : Fin n → ℕ` and `d : ℤ`. `minorFun c d` is the same function on `GL_n(ℂ)`.

## Results

* `contDiff_entry_complex`, `contDiff_det_complex`, `contDiff_submatrix_complex`,
  `contDiff_minor_complex`: the entries, the determinant, submatrices and the minors
  `Δ_{j+1}` are `ℂ`-smooth functions of a complex matrix (polynomials in the entries).
* `differentiableAt_minorMonomial`: `minorMonomial c d` is `ℂ`-differentiable at every
  invertible matrix. The integer power `det^d` is differentiable where `det ≠ 0`.
* `unitsExtension_minorFun_eventuallyEq`, `differentiableAt_unitsExtension_minorFun`: near an
  invertible matrix, the extension of `minorFun c d` by zero to all matrices
  (`unitsExtension`) agrees with `minorMonomial c d`. So it is `ℂ`-differentiable there.
* `rightDerivative_minorFun_I_smul`: for every matrix `X` and every `g ∈ GL_n(ℂ)`,
  `R(i X) minorFun(g) = i · R(X) minorFun(g)`. Here `R(X) f(g)` is the right derivative
  `d/dt f(g exp(tX))` at `t = 0` (`rightDerivative`).

## Proof

`rightDerivative_eq_fderiv` writes the right derivative as the Fréchet derivative of the
extension of `minorFun` at `g`, applied to `g X`. The `ℝ`-derivative is the restriction of
scalars of the `ℂ`-derivative given by `differentiableAt_unitsExtension_minorFun`, so it is
`ℂ`-linear in `X`.

## Provenance

Derived. The result is the holomorphy of the highest weight vector `det^d ∏ Δ_{j+1}^{c_j}` of
a representation of `GL_n(ℂ)`. It is used so that the complexified action of `𝔨_ℂ = 𝔤𝔩_n(ℂ)`
on this vector agrees with its right derivative along complex matrices. No literature statement
is claimed.
