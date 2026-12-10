# The norm-multiplier map on affine points and rational lifting

The equivalence `restrictedNormMultiplierAffinePointsEquiv` describes the
points of the norm-multiplier target on the spectrum of a coefficient algebra.
The general point description uses the relative global sections of the test
scheme. The affine sections isomorphism recovers the original coefficient
algebra, and extension of coefficients in both coordinates transports the
point description along this isomorphism. Its naturality gives
`restrictedNormMultiplierAffinePointsEquiv_naturality`.

The lemma `restrictedNormMultiplierHom_affinePoints` evaluates the scheme
homomorphism in these coordinates. It follows from
`restrictedNormMultiplierHom_points` and the naturality of the algebraic
norm-multiplier map under extension of coefficients.

If a rational point of the target has a preimage on adelic scheme points,
the point comparison expresses the adelic equality using the reduced norm
and multiplier of a scalar-extended similitude. The Hasse lifting theorem
`exists_restrictedNormMultiplier_of_adelic` produces a similitude over the
rational coefficient field. The affine-point equivalence gives a rational
scheme preimage. This proves `exists_restrictedNormMultiplierHom_rational_of_adelic`
over a tower of number fields, with rational specializations for an
involution of the second kind and for a hermitian twist with the same target.
