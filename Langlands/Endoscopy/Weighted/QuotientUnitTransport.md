# Quotient measures from a common unit mass

The normalized orbital integrals in Halleck-Dubé, *The weighted
fundamental lemma for non-split groups*, arXiv:2611.26750v1, §16.1 and
Lemma 16.14, use compatible quotient measures. This module derives a
criterion to compare two such measures when the Levi of a face has two
presentations. The argument uses locally compact groups and Weil
integration alone.

Let a continuous group isomorphism with continuous inverse match the
subgroups $H,T$ and the units $K,U$, with $U$ open. `unitQuotientEquiv`
maps a left coset to the coset of the image. Assume that each ambient
Haar measure assigns mass one to its unit and that each stabilizer
unit mass times the same extended nonnegative number $c$ is one.
`unitQuotientEquiv_preserves` proves that the induced map preserves
the compatible quotient measures, with the target group locally compact
and second countable and $T$ closed.

Indeed, `map_haar_of_unit_mul` evaluates the Haar proportionality
identity on the specified set and multiplies by $c$. The resulting
identity forces the scalar to be one. Apply this with multiplier one
for the ambient groups and with the common multiplier for the subgroups.
Transport compatibility by `isCompatible_map_equiv` and use uniqueness.

`unit_mass_mul_quotient` obtains a multiplier from an open subgroup
of mass one in a Hausdorff ambient group. Its image on the quotient has
mass $c$. The Weil formula `IsCompatible.measure_openSubgroup_eq_mul`
gives the required product even for a source measure pushed forward to
the subgroup, by evaluating it on the preimage of the unit.
