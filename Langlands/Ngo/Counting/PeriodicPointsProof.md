# Coefficient descent for affine group points

`Langlands.Ngo.Counting.periodicPoints` proves `PeriodicPointsStatement`, a point comparison for Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4 and Proposition 8.2.5, printed pp. 143–145.

In `GaloisPoint.coordinates`, change of coefficients acts by postcomposition with the field map. An embedding therefore induces an injection on points. A point descends if each of its coordinates is in the image, since the coordinate algebra map then factors through the range subalgebra, which is isomorphic to the source field.

Apply this criterion to the inclusion $U=K^I\subset K$. The image consists exactly of the inertia invariants, as the action on every coordinate is the field action. Invert this group isomorphism onto the invariants and then extend coefficients by $j:U\to E$. This gives the required homomorphism. Injectivity of the inclusion on points makes the common $U$-point unique, hence determines the homomorphism. The Frobenius identity follows on coordinates from equivariance of $j$.

For a point fixed by the $n$th power of Frobenius with $n>0$, each coordinate is fixed by the same power of the field automorphism. By `periodicField` each coordinate lies in $j(U)$, so the criterion applies again and gives the desired preimage.
