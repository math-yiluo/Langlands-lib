# Proof of the Euler–Poincaré principle

The theorem `eulerPoincarePrinciple` proves
`Langlands.RealReductive.EulerPoincarePrincipleStatement`. It follows the
compact cochain calculation of Labesse (1991, Proposition 12, printed
pp. 615–616) with the identity twist.

The compact integral against the Euler–Poincaré density is trace class
by `lefschetzTrace_eq_cochainTrace`. The identity on a finite-dimensional
cochain space has trace its dimension. The cochains in degree
`dim_ℂ 𝔤_ℂ + 1` vanish by the corresponding exterior-power dimension
bound. The Euler identity for the relative complex therefore identifies
the alternating sum of these traces with the alternating sum of the
cohomology dimensions in the statement.
