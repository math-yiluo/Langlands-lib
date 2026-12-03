# Change of additive character for the local zeta integrals of a summand

`divisionMemberZetaCharacterChange` proves
`DivisionMemberZetaCharacterChangeStatement`. It transports each zeta pair from
`ψ` to `ψ'` with the additive Haar measure fixed. The same test function and
matrix coefficient give the direct continuation.

At the finite place `w`, `padicAdditiveSelfDuality` writes `ψ'(x) = ψ(ax)`
with `a ∈ E_wˣ`. Inserting `a` as a scalar at `w` and the identity at all
other places gives a central adelic element. The proof restricts the unitary
right action to the closed irreducible summand `T` and applies
`exists_eq_scalar_of_unitary_commute`. The central element acts there by a
nonzero scalar `c`. Thus every `memberCoefficients` function satisfies
`f(xa) = c f(x)` on the units. Both terms vanish off the units.

The reduced trace scales linearly under scalar multiplication, so the Fourier
transform for `ψ'` at `y` equals the transform for `ψ` at `ay`. The proof
changes variables by this scalar homeomorphism. The determinant of its
underlying linear map is `a^(n²)`, where `n = r + 1` is the degree of the
algebra. `padicLinearHaarScaling` gives the pushforward density
`|a|^(-n²)`. In the shifted dual integrand, the inverse substitution gives
`f((a⁻¹z)⁻¹) = c f(z⁻¹)` and contributes
`|a|^(-n(s + δ − n))` from the norm power, with `δ = (n − 1)/2`.
The resulting dual integral is multiplied by `c |a|^(-n(s + δ))`.
The same substitution transfers absolute integrability on the original
right half-plane.

The normalized absolute value gives `|a⁻¹| = q_w^(-ord_w(a⁻¹))`.
Consequently the multiplier is the product of the nonzero constant
`c |a|^(-nδ)` and the evaluation of the rational monomial
`X^(n ord_w(a⁻¹))` at `q_w^(-s)`. The continuation lemma
`HasRationalContinuation.monomial_mul` multiplies the dual continuation
by these factors. The monomial depends only on the two characters, the
place and the degree, so both summands can use it in a comparison.

Godement–Jacquet, *Zeta Functions of Simple Algebras*, 1972, §3,
printed pp. 29–31, use this Fourier kernel and zeta integrand and
normalize the Fourier measure by self-duality. For the fixed measure
in the proof, evaluating the dual term at `1 − s` gives the quotient
multiplier `c |a|^(n(s − (n + 1)/2))`. Changing the self-dual measure
for `ψ` to the self-dual measure for `ψ'(x) = ψ(ax)` scales it by
`|a|^(n²/2)`. The measure enters twice in the dual integral and once in
the direct integral, so the quotient gains one factor of `|a|^(n²/2)`.
This recovers the normalized exponent `n(s − 1/2)` in
Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques*, 1984, B.1.e, printed p. 80.
