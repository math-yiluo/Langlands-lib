# Compact spherical coefficients of cuspidal inducing forms

The probability Haar measure on the actual local integral subgroup and the
restriction of the volume-one spherical Haar measure compute the same
integrals. `localIntegral_eq_sphericalSubgroup` identifies the subgroups, and
`localGL_topology_eq` transports the topology used for Haar measure. The
normalization factor in `integral_probabilityHaar` is one because the ambient
Haar measure assigns mass one to the spherical subgroup.

At a place outside the exceptional set, `CuspidalSpectralPresentation.corner_eq_smul`
gives the standard scalars on the spherical fixed space of the entire
restriction of the cuspidal realization. Evaluation of a realized vector at an
adelic point is a complex linear functional. The compact coefficient
comparison `integral_translate_eq_averagedBorelSphericalSection_mul` identifies
the compact average of a fixed cusp form with its evaluation at that point
times the normalized spherical coefficient of a Borel principal series with
the given spectrum.
