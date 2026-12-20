# Compact normalization at fixed orbit representatives

Fix a local Levi, a real cocharacter frame with bijective height map,
and a Lie element \(y\) satisfying `RationalPinned.Represents` for
a toral point \(X\). Suppose `LocalOrbit` data for \(y\) have been
chosen, including the representatives of the rational classes and the
containment of their ambient stabilizers in the Levi.

`LocalOrbitStandardStatement` asserts that for **this choice** there
is a unique compatible system of stabilizer and quotient measures
giving the largest compact subgroup of every stabilizer mass one.
The ambient group measure is the one in `LocalLevi.data`. The
statement does not require a choice of common torus for all the
stabilizers.

This is an internal consequence of the toral centralizer description
for a regular parameter and uniqueness of normalized Haar and quotient
measures. It supplies the `Standard` convention of `LocalOrbit` for
the quotient integrals of Halleck-Dubé, Definition 16.1, p. 149.
`CompactLieMeasure` describes the subsequent conversion to reduction
Haar measure. Matching centralizer measures for two groups as in
Remark 17.7, p. 173, is a separate condition.
