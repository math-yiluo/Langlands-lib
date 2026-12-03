# Decay of a discrete-series wave packet on a semistandard Levi

`leviDiscreteSeriesWavePacketDecayStatement` proves
`LeviDiscreteSeriesWavePacketDecayStatement` in
[`RationalSemistandardWavePacketWeakPacketDecayInputs`](RationalSemistandardWavePacketWeakPacketDecayInputs.md).
This is the case of Waldspurger's Proposition VI.3.1 in which the parabolic is
the whole group, applied to the Levi `M`. The proof combines Fourier decay in
the valuation lattice of `M` with the coefficient bound of Corollary III.1.2
on its norm kernel.

The proof transports the inducing discrete series, its Borel quotient Haar measure and its
coefficient tensor to the model of `M` carrying the compact trace. Square
integrability transfers to the quotient by a split component of that model.
The Cartan covering and the simultaneous compact-open basis furnished by
`hasSpecialPacketCompact` give the hypotheses of
`hasRapidlyDecreasingCoefficientsOn_of_squareIntegrable`. The resulting decay
on the norm kernel applies to every tensor coefficient.

Write `M¹` for the common kernel of the norms of the rational characters and
`A` for the points of the split component. The quotient `M/(M¹ A)` is finite.
For each coset choose a representative `t`. A point of that coset has the
form `g = n t z` with `n ∈ M¹` and `z ∈ A`. Right translation by `z` preserves
the norm of the coefficient because the central character is unitary.
The coefficient at `n t` is that of a translated tensor at `n`. The function
`Ξ^M` is invariant under translation by `z`, and right translation by `t⁻¹`
bounds `Ξ^M(n)` by a constant times `Ξ^M(g)`.

The height of `z` is bounded by an affine function of the sum of absolute
valuations of finitely many rational characters. Each such valuation at `z`
is the valuation at `g` minus that at `t`, since it vanishes at `n`. The
valuation at `g` is bounded by a constant times `‖k(g)‖`, where `k(g)` is the
valuation vector in the character coordinates of the chosen Levi model.
This follows by restricting the rational character along the canonical
isomorphism of the two models and applying
`exists_abs_rationalCharacterValuation_le_coordinates`. By subadditivity
of height, for a constant `L_t > 0`,

`1 + σ(g) ≤ L_t (1 + σ(n)) (1 + ‖k(g)‖)`.

For `r ≥ 0`, this bounds the product of the two decay weights at `n` and `k(g)`
by `L_tʳ (1 + σ(g))⁻ʳ`. Summing the constants over the finite quotient gives a
bound for the product of the tensor coefficient norm and `(1 + ‖k(g)‖)⁻ʳ`.

Pushing the given measure forward through the circle coordinates yields a
finite left-invariant measure on the product of circles. Character evaluation
at `g` is the torus character with index `k(g)`, so the scalar integral is a
Fourier coefficient of the smooth density. Compactness bounds its partial
derivatives of each fixed order. `norm_torusFourierCoeff_le_rpow` bounds the
Fourier coefficient by a constant times `(1 + ‖k(g)‖)⁻ʳ`. The coefficient
tensor is independent of the integration variable and factors out of the
integral. The preceding product estimate then gives the claimed decay at
order `max r 0`, which implies the bound at order `r` because the height is
nonnegative. The model's matrix height is the restriction of the ambient
height, and `literalXi` transports its spherical function to the literal Levi.

`commonLeviWeakPacketDecayStatement_of_expansion` applies this bound to the
finite collection of Levi packets in `commonLeviWeakPacketDecayStatement_of_inputs`.
Its premise is the pointwise expansion `CommonLeviWeakTermExpansionStatement`.

## Source

Waldspurger, Corollary III.1.2 (printed pp. 263–264) and Proposition VI.3.1,
especially the Fourier estimate (4) on p. 303. [La formule de Plancherel pour les groupes p-adiques](https://doi.org/10.1017/S1474748003000082)
