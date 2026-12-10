# Twisted commutants in cyclic coordinates

Let `c : E ≃ₐ[F] L^{m+1}` be coordinates in which an automorphism `σ` of `E` shifts the
coordinates, `c(σ a)_i = c(a)_{i+1}` for `i < m`, and applies an automorphism `τ` of `L` at the
last coordinate, `c(σ a)_m = τ(c(a)_0)`. Let `Z ∈ M_n(E)` have invertible coordinate matrices
`z_i = c(Z)_i` (entrywise) with ordered product `ẑ = z_0 ⋯ z_m`.

## Main declarations

- `cyclicMatrixCoordinate c i X`: the `i`-th coordinate matrix of `X ∈ M_n(E)`; a matrix is
  determined by its coordinates (`matrix_ext_cyclicMatrixCoordinate`).
- `cyclicPartialProduct z k = z_0 ⋯ z_{k-1}`, with `prod_ofFn_eq_cyclicPartialProduct_mul`
  relating the last partial product to `ẑ`.
- `cyclicMatrixCoordinate_eq_conj`: on the twisted commutant `{X | Z σ(X) = X Z}` the coordinates
  are `X_k = P_k⁻¹ X_0 P_k` with `P_k` the partial products.
- `cyclicMatrixCoordinate_zero_mem`: the zeroth coordinate of an element of the twisted
  commutant lies in the fixed algebra `{Y | ẑ τ(Y) ẑ⁻¹ = Y}`.
- `twistedCommutantFirstCoordinate`, `twistedCommutantFirstCoordinateEquiv` (**the twisted
  commutant in cyclic coordinates**): the zeroth coordinate is an isomorphism of `F`-algebras from
  the twisted commutant onto the fixed algebra of `ẑ`; the inverse is `cyclicCoordinatePreimage`,
  the matrix with coordinates `P_k⁻¹ Y P_k`.
- `trace_cyclicMatrixCoordinate_eq`: all coordinates of an element of the twisted commutant have
  the same trace.
- `algebraTrace_trace_eq_of_twistedCommutant`: on the twisted commutant,
  `Tr_{E/F}(tr X) = (m + 1) Tr_{L/F}(tr X_0)`.

## Proofs

Write `Z σ(X) = X Z` in coordinates: for `i < m` it reads `z_i X_{i+1} = X_i z_i`, and at the last
coordinate `z_m τ(X_0) = X_m z_m`. The first `m` equations give `X_k = P_k⁻¹ X_0 P_k` by induction,
and substituting into the last gives `ẑ τ(X_0) ẑ⁻¹ = X_0`. Conversely, for `Y` in the fixed algebra
the matrix with coordinates `P_k⁻¹ Y P_k` satisfies all equations, so the zeroth coordinate is
bijective. Conjugate matrices have the same trace, and `Tr_{E/F}` of a coordinate family is the sum
of the traces `Tr_{L/F}` of the coordinates (`Langlands.Algebra.RestrictScalarsTrace`).

## Origin

The standard description of twisted centralizers for the shift on `L^{m+1}` in base change for
`GL_n` (J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter 1, §1).
