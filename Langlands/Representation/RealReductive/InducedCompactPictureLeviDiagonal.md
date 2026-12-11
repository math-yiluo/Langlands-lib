# The diagonal compact-picture integral in Levi coordinates

`ParabolicPair.integral_leviSliceCharacterIntegrand_eq_diagonal` identifies the
product Haar integral of the Levi-slice character integrand with the iterated
integral of the diagonal compact-picture tests paired with the inducing
character on `⁰M`. The Haar measures on the Levi slice and on the split and
nilradical factors use the same normalization on both sides.

The proof transports the product measure by `leviSliceCoordinates`, inversion
on the compact subgroup, and the associativity and symmetry of product measures.
At almost every Levi-slice point the ambient and Levi discriminants are nonzero.
There the inducing character factor is `exp(ν(H)) Θ(m)`. Multiplying it by
`exp(ρ(H))` gives the exponential in `inducedLeviTestCoefficient`.

The coefficient has common compact support in `m` and `(H,n)`, uniformly in the
compact variables. Its product with the locally integrable `Θ(m)` is therefore
integrable for the transported product measure. Fubini integrates in `(H,n)`
first to recover `inducedLeviTest`, and then integrates in `m` and the compact
variable.
