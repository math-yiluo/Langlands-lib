# Vanishing of cuspidal coefficients near the nonzero singular locus

The theorem `eventually_simpleCoefficient_eq_zero` in
`Langlands.Representation.GodementJacquet.SimpleAlgebra.CuspidalCoefficientSupport`
concerns a finite-dimensional simple algebra `B` with its module topology over a
`T₁` topological field `F`. If `ρ` is absolutely cuspidal and `f ∈ simpleCoefficients ρ`,
then every nonzero nonunit `x₀ : B` has a neighborhood on which `f` vanishes.
Here `simpleCoefficients ρ` is the span of the bi-smooth coefficients extended by zero to `B`.

## Proof

The algebra is Artinian and simple, hence semisimple. On the left regular module,
the image of right multiplication by `x₀` has a linear projection. Applying this
projection to `1` gives `s x₀` with `x₀ s x₀ = x₀`. For `t = s x₀ s` one has
`x₀ t x₀ = x₀` and `t x₀ t = t`. The idempotent `e = 1 − t x₀` satisfies
`x₀ e = e t = 0`. Its nontriviality uses that `x₀` is nonzero and is a nonunit.

Near `x₀` the element `r(x) = e + t x` tends to `1` and lifts to a unit tending to `1`
in the unit group. For `y = x r(x)⁻¹` this gives `t y = 1 − e`. If `1 + w` is an
upper-corner unipotent for `e`, then `k(x) = 1 + y w t` likewise lifts to
a unit tending to `1` and satisfies `k(x)y = y(1 + w)`.

For a coefficient `ℓ(ρ(g)v)` with `ℓ` in the smooth dual and `v` smooth, consider
the vectors whose coefficients against `ℓ`, evaluated at `y = x r(x)⁻¹` for
units `x` near `x₀`, eventually vanish. These vectors form a linear subspace.
The identity with `k(x)` puts every Jacquet relation `ρ(1 + w)v' − v'` in this
subspace, because `k(x)` eventually lies in the stabilizer of `ℓ`. Absolute
cuspidality makes the subspace the whole representation. The unit `r(x)` eventually
fixes `v`, so the coefficient also vanishes at `x`. Taking finite linear
combinations and using the zero extension gives the asserted neighborhood vanishing.

## Origin

Godement and Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
260, Springer, 1972, Proposition 5.1(1) on printed p. 56 and Lemma 5.2 on printed
pp. 57–58, use Jacquet vanishing to control the support of an absolutely cuspidal
coefficient as a diagonal matrix degenerates. The proof here uses the same contraction
of an upper-corner unipotent subgroup, with a local correction built from a generalized
inverse at each nonzero singular point.
