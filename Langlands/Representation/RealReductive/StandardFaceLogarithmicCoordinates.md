# Logarithmic coordinates on a standard face

Fix a basis for the central split range of a minimal pair and let the active
simple roots be those with nonzero restriction to the face. The linear
equivalence `StandardFace.jointLogarithmicCoordinates` reads the central
coordinates and the negatives of the active simple roots on the face split
part. Its inverse, followed by inclusion, is `chamberFaceJointDirection`.

Indeed, the projection that retains the joint coordinates recovers its input
on the image of this direction. For a general point of the minimal split
part, adding back the complementary offset recovers the original point.
The complementary coordinates vanish precisely on the face split part,
which proves that the direction gives the required bijection.

`CoefficientExpansion.affineLogarithmicWeightEquiv` subtracts the complex
lift of the half-sum of roots and reads the resulting functional on the
coordinate basis. Its inverse extends the coordinates by linearity and adds
back the half-sum. Since the minimal half-sum restricts to the face half-sum,
reading a normalized weight in the joint direction agrees with taking the
normalized face coordinates of the restricted exponent.

These are linear algebra consequences of the standard-face root identities
used in passing from the chamber to the face in Casselman and Miličić (1982), §6.
