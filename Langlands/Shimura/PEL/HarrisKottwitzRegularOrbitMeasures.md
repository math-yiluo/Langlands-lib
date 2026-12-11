# Compatible measures for regular geometric terms

`regularGeometricOrbitalData_of_stableClass` constructs the orbital and
rational quotient measures of a rational point from the reference Haar
measures of its regular stable class in a division group. The construction
uses the topology of the adelic slice, whose factors are the real
norm-one group and the finite adelic group.

A rational conjugator identifies the two centralizer algebras with
involution. Extending it on both factors identifies the reference slice
with the centralizer of the rational point, and carries the reference
rational diagonal to the rational subgroup in that centralizer.
The product of the reference Haar measures pushes forward to Haar
measure on the centralizer. Regularity makes the centralizer algebra
commutative, so this measure is also right invariant. Quotient integration
gives the orbital measure for the supplied ambient Haar measure.

The induced map of rational quotients preserves compatibility with
counting measure on the diagonal. The diagonal is discrete in the
adelic slice, so uniqueness of the compatible quotient measure shows
that any orbital data with this transported centralizer Haar measure
has the reference rational covolume. This supplies the covolume
normalization used in the regrouping underlying Kottwitz (5.2).
