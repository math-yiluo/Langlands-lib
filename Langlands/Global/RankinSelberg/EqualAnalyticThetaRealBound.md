# The adelic theta estimate with a real decay exponent

`thetaNormRealBound` proves `ThetaNormRealBoundStatement`. Let `Q` be a compact set of
invertible adelic matrices and let `Ψ` be a dominated row function. The sum of
`|Ψ(ξ A(x) q)|` over nonzero rational rows `ξ` is bounded by `K exp(-r t)` whenever
`q ∈ Q`, each coordinate of `x` is at least `t`, and `r > n [F:ℚ]`. The diagonal
matrix `A(x)` has entries `exp(x_j)` at the archimedean places and is the identity
at the finite places. The bound holds for every real `t`.

The proof chooses an integer `N ≥ r` and uses `norm_rowMul_torInf_le` to bound each
summand by a constant times `exp(-N t)` times the lattice weight of exponent `N`.
Domination also bounds the summand by a constant independent of all the variables.
It raises these two bounds to the powers `r/N` and `1 - r/N`, respectively, and
multiplies them. The resulting weight has exponent `r` on the same lattice.
`summable_integralRows` gives convergence because `r > n [F:ℚ]`.

On the scalar ray `x_j = t`, the ability to choose `r` arbitrarily close to
`n [F:ℚ]` from above gives growth bounds as `t` tends to minus infinity. This is
the range needed when taking a Mellin transform on a sharp right half-plane,
as in Godement–Jacquet, *Zeta Functions of Simple Algebras* (1972), Theorem 13.8.
