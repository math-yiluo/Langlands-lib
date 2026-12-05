# Affine centre coordinates on a singleton residue wall

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §III.6, pp. 660–662,
move a singleton contour across the hyperplane where the singleton parameter
exceeds the first parameter of an interval of the same block rank by one.
The new partition joins the singleton, in first position, to that interval.
The following coordinate identities give the parameter change between the
residue in (3) and the joined partition used in (6).

`singletonCrossingBase` uses the real part of the pole, which is independent
of the transverse coordinate. Its difference of real centres is half the sum
of the two lengths. `intervalCentreLine_at_singletonPole` expands the pole
into its real and imaginary parts and uses the projection along the line to
identify the imaginary coordinates on the crossing plane.

`intervalCentreJoinBase` keeps the other real centres and assigns the merged
interval its length-weighted real centre. The offsets of the two old centres
are half the second length and minus half the first length. The weighted
centre identity for `intervalJoinEquiv` gives the rank-weighted central
equation. The imaginary coordinates of `singletonPoleJoinCentres` use the
inverse of `intervalCentreJoinIsometry`, which replaces the two equal
imaginary centres by one. `intervalCentreLine_singletonPole_join` proves
that these joined coordinates leave all other intervals fixed and that the
two original arrays concatenate to the new array.
