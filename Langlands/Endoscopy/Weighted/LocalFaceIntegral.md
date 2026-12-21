# Integrating a rational face weight

This module derives the face integrals for the local class sums in
Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, pp. 149–150, §16.1. The face terms arise when applying
the geometric weight splitting used in Lemma 16.14, formula (16.2.2),
p. 154. The descent and integrability arguments below are internal.

For a rational cocharacter $\nu$, `faceWeight` uses the negative heights
of the rational charts contained in $P_\nu$, projected to the relative
space of the zero roots of $\nu$. Multiplying on the left by a point of
$M$ translates every projected vertex by the same vector. Translation
invariance of Euclidean volume yields `faceWeight_levi_mul`. Since the
ambient stabilizer of each representative lies in the image of $M$,
`orbitFaceWeight` descends to its left quotient. Multiplication on the
right by a point of the integral model leaves every height fixed.

`faceIntegral` sums the integrals of `faceIntegrand` over the rational
classes with the original character, ambient discriminant factor, unit
test and quotient measures. The formula `localBlock_faceTerm` follows
from the projected weight comparison in `LocalChamberEquiv` and descent
applied to the chosen representative of the coset. Summing gives
`localBlock_faceValue`.

The entire integrand is locally constant since the integral subgroup is
open and preserves the Lie lattice. Its support lies in the inverse image
of the lattice on a closed orbit. The semisimplicity argument of
`LocalFamilyCosets` gives closedness, and `RationalLie.compact_orbit_lattice`
gives compactness of that inverse image. The quotient measure is regular,
so this proves integrability. Local compactness and second countability
also give s-finiteness. These arguments require neither characteristic
zero nor a maximal compact normalization of the stabilizer measure.

For a relative root set, each face has a rational cocharacter defining it,
and its face space is the space cut out by the zero roots. Consequently
`localBlock_integrable` applies to every face. `localBlock_admissible`
additionally assumes positivity and orthogonality of the negative heights
on the chambers. The identification with an orbital integral on a smaller
Levi requires a separate parabolic descent argument.
