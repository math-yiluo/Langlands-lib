# From one local moment formula to all auxiliary rows

`RootInduction.LocalData.DecomposedPlace.factorOfSimple` constructs a
`LocalFactor` of positive degree at an integral regular parameter. It uses a
point in the endoscopic toral quotient at which the reduced discriminant has
order at most one. The decomposition homomorphism $f : \Delta \to \Gamma$
may have proper image. The other inputs include an invariant metric, the
prime exclusions for the Weyl group and the two finite groups, the local
formula `TransverseMomentStatement` and a common nonzero mass for the
original, induced and lower rows. The original mass uses the character
`X.character b` from the inverse parameter. The induced and lower masses
use constant coefficients one.

The construction isolates the scalar step in Halleck-Dubé, §16.4,
Lemmas 16.17 and 16.20–16.22 (pp. 155–165). `auxiliaryOrders_of_bound`
applies the integral order calculation directly to the pulled back action.
Twice the order of the reduced discriminant is the sum of the orders
of the full and endoscopic products. A sum bounded by two allows four
order patterns. Three have order zero on the complement of the
Levi $M$. In these cases all roots outside $M$ are units and none can
be transverse. In the fourth case the complementary order is two and all
Levi roots are units.

For a transverse root outside $M$ with rational value of order one,
`commonMoment_of_mass` gives the normalized first moment $(1-q^{-1})m$
on every row containing the root, where $q$ is the local residue cardinality
and $m$ is the common mass. The proof applies the local formula directly
on the original group. On each induced or lower row,
`InducedDatum.moment_of_transverse` uses divisibility of Weyl group orders,
restriction of transversality and equality of root values. The coroot
length in the normalization belongs to the local fixed space of that row.
`factorOfMass` packages these tests under the order alternatives alone.
Neither the local moment formula nor the common mass is proved here.
