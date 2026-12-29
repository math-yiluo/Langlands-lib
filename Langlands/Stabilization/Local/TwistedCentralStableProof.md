# Descent in the two variables of the compact integral

`twistedCentralStable` proves `TwistedCentralStableStatement`. On character
tests each stable orbital form is a finite sum of the individual forms.
Consequently the ordinary kernel is contained in the stable kernel. The
resulting map of quotients is onto because every stable class has a test
representative.

For the distribution variable, compose the map of
`twistedCentralGeom` with the finite combination of measured generators.
Its kernel contains the kernel of the unweighted projection by the
assumption on central relations and the inverse-character identity.
The support lifting hypothesis supplies a presentation of each stable
geometric distribution.

For the test variable, suppose all individual regular integrals vanish.
Cut the test by the indicator of the image heights of the finitely many
points in the presentation. `twistedCentralSlice` gives a compact
realization. The regular orbit comparison puts this realization in the
kernel of the upper ordinary quotient. The common cutoff formula of
`twistedCentralGeom` now gives zero.

The linear algebra lemma `factorPair` chooses a presentation for each
stable distribution, proves linearity by independence of the presentation,
then factors through the quotient of the tests. Expansion on the generators
gives the sum of central integrals. This formula implies uniqueness by
surjectivity of the map from tests to classes.

Finally enlarge the projected compact bound to a compact neighborhood.
For a carrying set avoiding its conjugacy saturation, the closure still
avoids the saturation of the original bound. Apply the support lifting
hypothesis to this particular set and evaluate on the resulting family.
The projected bound for the upper integral gives the required vanishing.
