# The centre space after joining two intervals

`intervalJoinLengths` removes an interval and adds its length to the interval
at a specified position in the remaining list. For intervals of equal block
rank, `intervalCentreJoinLift` copies the imaginary translation of the joined
centre onto its two original intervals. This preserves the rank-weighted
central equation.

`intervalCentreJoinIsometry` identifies the Euclidean centre space of the
joined list with the imaginary crossing plane. The proof splits the sum of
squared block coordinates at the removed interval, then combines the two
terms with equal centre coordinates. Conversely, orthogonality to the normal
means that the centres agree. Deleting the repeated coordinate recovers the
joined vector. `setIntegral_intervalCentreJoin` transfers integration on an
open ball of that plane to integration on the same-radius open ball of the
joined space, preserving intrinsic Euclidean volume.

This is the imaginary part of the coordinate comparison in C. Mœglin and
J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Annales scientifiques de
l'École Normale Supérieure 22 (1989), §III.6, pp. 660–661, between the residue
plane in (3) and the joined interval in (6). The Euclidean metric is the one
induced by repeating each interval translation in all its block coordinates.
