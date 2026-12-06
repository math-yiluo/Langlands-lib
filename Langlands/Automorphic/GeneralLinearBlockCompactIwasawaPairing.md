# Compact Iwasawa pairing with a block constant term

`GeneralLinearBlockCompactIwasawaPairingStatement` concerns a standard block
parabolic \(P=MU\) of \(\mathrm{GL}_n\), with standard compact subgroup \(K\).
The test on \(P(F)\backslash G(\mathbb A_F)^1\) is measurable and invariant on
the left under \(P(F)\) and \(U(\mathbb A_F)\). On the relative split, norm-one
Levi and compact coordinates its value is a scalar weight of the split
coordinate times the compact average of an angular function times a Levi
coefficient. The input to the constant term is continuous and rationally
invariant. Its constant term has moderate growth, and the Levi coefficient
is continuous, rationally invariant and rapidly decreasing on representatives
of \(M(F)\backslash M(\mathbb A_F)^1\).

Under absolute integrability of the test paired with the constant term, the
quotient integral equals a positive normalization constant times the
relative split integral. In coroot coordinates the latter uses the parabolic
inverse-modulus density and the conjugate of the scalar weight. Its inner
integral pairs the unaveraged angular function against the Levi pairing of the
constant term. The conjugated terms are the test factors throughout.

This identity is derived from `exists_integral_parabolicQuotient_eq_split`,
`leviPairingContinuity` and `blockCompactAveragePairing`.
The proof factors a compact parabolic element into a unipotent element and a
norm-one Levi element. Normality of the unipotent radical, commutation of the
relative split point with the Levi and invariance under the radical give
compact covariance on representatives. Rational Levi invariance descends
that identity to the quotient. Continuity and the uniform bound on the
compact range of the ambient parameter give integrability of the unaveraged
product against compact Haar probability and finite Levi quotient measure.
The compact averaging identity removes the average under the integral.
The quotient projection from the Levi fundamental domain and the swap of
product coordinates identify this integral with the Levi and compact
integral in the split formula.
