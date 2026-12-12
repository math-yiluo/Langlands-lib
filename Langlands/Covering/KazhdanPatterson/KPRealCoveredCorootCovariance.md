# Coroot covariance of real covered intertwining integrals

`KPRealCoveredCorootCovarianceStatement` gives upper invariance and two real
coroot identities for an absolutely convergent local intertwining integral of
an adelic Kazhdan–Patterson section. For an adjacent output root `(i, j)` and
permutation `s`, the local character and height terms belong to the input
root `(s⁻¹ i, s⁻¹ j)`. The positive coroot acts on the integral by the
exponential of their sum with the simple half-modulus contribution `1`.
When the input root character has odd real parity, evaluation at a lift of
the adjacent half-turn negates the integral.

The covered Borel law conjugates the coroot by the inverse permutation lift.
Reindexing the real inversion Jacobian by the allowed upper entries identifies
it with the ratio of the Borel half moduli before and after conjugation. The
positive coroot therefore replaces the source half-modulus contribution by
the output one. The half-turn has absolute diagonal entries all equal to `1`,
so its Jacobian is `1` and the input parity gives the output sign.

This combines the real coroot action on inducing sections with the
inversion-coordinate form of the intertwining law in Kazhdan–Patterson,
*Metaplectic forms* (1984), Proposition I.2.3(a), printed pp. 62–63. The
half-turn identity supplies the cancellation for the real archimedean
normalization in Proposition I.6.1, printed p. 102.

`kpRealCoveredCorootCovarianceWithSign` retains the degree-one half-turn
scalar in both parities. The sign of the conjugate negative unit coroot
passes through the shorter integral because the inversion Jacobian is one.
