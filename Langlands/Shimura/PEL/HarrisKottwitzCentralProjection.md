# Compact central projection of stable orbital integrals

For a semisimple real representative, the map from its real centralizer
quotient to the norm-one group is a closed embedding with image the normalized
orbit. For a test function \(f\), its restriction to the multiplier level of
the representative is a scalar times its compactly supported restriction to
the norm-one group. The jointly weighted function of a central translating
point and an orbit point therefore has compact support. Its support is
contained in the preimage of a compact set under the product of the identity
on the compact centre and the orbit embedding.

Fubini's theorem exchanges the central average and each orbital integral.
The finite signed sum then commutes with the central integral.
`stableOrbitalIntegral_centralAverage_eq` applies the real central translation
identity to each semisimple stable class. At trace-density scale \(1\), tests
with equal stable orbital integrals on every semisimple class still have equal
stable orbital integrals after averaging against any continuous complex weight
on the compact centre with a finite Borel measure.

`exists_centrallyCovariant_pair_eq_stableOrbitalIntegral` takes the weight to be
the inverse central character and the measure to be probability Haar. An
element of the full real centre factors as a positive real scalar and a point
of the compact centre. The original covariance under positive scalars and
Haar invariance on the compact centre give full covariance of the averaged
tests. Their integrated operators agree with the original ones on every real
representation with the inverse character by
`integral_centralAverage_smul_action`, so their trace values agree there.

This is the compact central projection for the geometric comparison used with
Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §4, pp. 660–661. The Library's source
identifier is `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
