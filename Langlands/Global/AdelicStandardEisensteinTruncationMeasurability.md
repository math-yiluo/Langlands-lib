# Joint measurability of truncated standard Eisenstein families

`Langlands.Global.NormOneTruncationStandardEisensteinFamilyMeasurabilityStatement`
fixes a standard parabolic, the compact Iwasawa data for it and the minimal
parabolic, the truncation parameter, and a norm-one Haar measure. The
inducing functions are continuous and left invariant under the inducing
quotient subgroup. The finite combination agrees with the standard
Eisenstein sums in a sufficiently regular chamber and is scalar meromorphic
at every adelic group point, with common holomorphy domain \(D_E\).

On a compact set \(C\) of imaginary spectral coordinates with image in
\(D_E\), the truncation is jointly almost everywhere strongly measurable
in the parameter and the point of \(G(F)\backslash G(\mathbb A)^1\). The
measure is the product of Lebesgue measure restricted to \(C\) with the
quotient of the given norm-one Haar measure. This is the joint measurability
conclusion in `LocalTruncatedEisensteinFamilyUniformInnerProductStatement`
for each fixed truncation parameter. The automorphic-function component of
`IsSquareIntegrableInducedForm` supplies the left invariance and continuity
of its inducing vectors.

## Source

Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
series* (2011), §2, pp. 311–312 (PDF pp. 320–321), gives the standard
Eisenstein sum in the regular chamber, the Working hypothesis and the
pointwise truncation formula. The conclusion here derives joint
measurability from the scalar continuation and that sum. The registered
source is `lapid-2011-asymptotic-inner-product-truncated-eisenstein` with
SHA-256 `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.

## Lean proof

`aestronglyMeasurable_normOneTruncation_standardEisensteinFamily` uses
`exists_isStandardRegularParameter` and
`isOpen_setOf_isStandardRegularParameter` to obtain a nonempty open
chamber in complex linear coordinates. On that chamber, the
height-twisted coset series give Borel group slices by
`measurable_standardEisensteinFamily_of_regular`.
`scalarMeromorphicSliceMeasurability` extends Borel measurability to every
parameter in \(D_E\).

Independently, `standardEisensteinFamilyRationalInvariance` extends
pointwise left rational invariance to \(D_E\) by meromorphic uniqueness.
Restriction to the norm-one subgroup preserves Borel measurability, and
the norm-one rational subgroup maps into the full rational subgroup.
The theorem
`ArthurTruncation.aestronglyMeasurable_normOneTruncation_imaginary_family`
then uses scalar holomorphy for continuity in the compact spectral
variable. It applies measurable parameter integration and quotient
descent for the two quotient spaces in the truncation formula.
