# Cuspidal data on the full parabolic of induction in stages

The full parabolic in `CuspidalInductionStages` has the original split part
and zero Levi subgroup. Its inducing Hilbert representation is specified up
to an intertwining isometry, and its exponent agrees on the split part. This
module uses precisely those identifications to obtain the derived presentation
for the normalized induction on the full parabolic.

`HasCompactCoefficient` gathers the conditions on the representation of a
realized subgroup. These include admissibility, irreducibility, unitarity,
square integrability of matrix coefficients for a Haar measure and a compact
factor standard model. To transport them across equal subgroups, first
identify the subgroups by substitution. Their maximal compact subgroups agree
by the ambient membership test. The inverse isometry gives admissibility,
while the isometric equivalence transports irreducibility and unitarity.
Writing vectors as images shows the matrix coefficients agree for the same
measure. The compact factor model transfers by change of realization followed
by the equivalence of Harish-Chandra modules induced by the isometry.

`full_hasSplitExponent` transfers the weight and exponential identities along
the given restriction of exponents. The split and Levi subgroups agree by
their descriptions using the split part. With the transported coefficient
conditions this gives `full_hasCuspidalData`. Finally `full_presentation`
uses the admissibility supplied by `IsVoganCuspidalRepresentation` and applies
`HasCuspidalData.exists_presentation` to the full parabolic. The resulting
derived value is the pair module for the full normalized induction occurring
in the comparison of cuspidal summands.
