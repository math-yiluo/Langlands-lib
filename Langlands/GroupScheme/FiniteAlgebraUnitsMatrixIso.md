# The matrix chart of an already split algebra on its unit group scheme

Let `e : A ≃ₐ[F] Matrix (Fin n) (Fin n) F` be a chart over the base field.
For a commutative `F`-algebra `R`, `matrixChartBaseChange e R` tensors `e`
with `R` and applies `matrixEquivTensor` in the direction from tensors to
matrices. It is an `R`-algebra equivalence whose value on `r ⊗ a` is `r`
times the matrix obtained from `e a` by applying `algebraMap F R` to each
entry. This computation proves compatibility with scalar multiplication and
with changing the coefficient algebra.

`matrixChartIso` constructs the isomorphism from the unit group scheme of
`A`, for a supplied basis, to `GL_n`. On a test scheme the point model first
uses `FiniteAlgebraUnits.pointsEquiv` to take units over the relative global
sections and then applies the extended chart to those units. Naturality and
`isoOfPointModels` give the isomorphism. The identity
`matrixChartIso_affinePoints` transports the point formula from global
sections to affine coefficients using
`Corepresented.map_affineSectionsIso_pointsEquiv` and the naturality of the
extended chart.
