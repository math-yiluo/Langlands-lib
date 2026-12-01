# Uniform fiber bounds for square triangular conjugation charts

The square chart from `GeneralLinearTriangularConjugationChart` takes the raw
entries of an upper triangular factor `p` and an invertible conjugator `k` to
the entries of `p k⁻¹ t k` together with the retained entries of `k`. For a
fixed field, rank and choice of retained coordinates, the natural number in
`generalLinearTriangularConjugationFibers` bounds the number of nonsingular
preimages of every target point for every invertible matrix `t`. A nonsingular
source point has invertible factors and a nonzero chart Jacobian determinant.

To describe each fiber by a square polynomial system, the proof multiplies
all its coordinate equations by `det k`, replacing `k⁻¹` by its adjugate in
the resulting matrix component. The entries of `t` and of the target are
parameters in the coefficient ring of the system, so every fiber is an
evaluation of the same polynomial system. At a chart preimage, the
product rule gives the differential of the cleared system as `det k`
times the chart differential. The other term vanishes because the original
fiber equations vanish at that point. The strict derivative of polynomial
evaluation is its formal Jacobian, so the resulting polynomial solution is
nonsingular. The chart coordinates give an injection of the nonsingular
fiber into the nonsingular solutions of the specialized system. The uniform
bound in `NonsingularPolynomialSystemBound` applies to every specialization.
