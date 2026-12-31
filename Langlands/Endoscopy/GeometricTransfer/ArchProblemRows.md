# Matching sums under Levi restriction

This is the source calculation for the restriction argument of Mœglin–Waldspurger, volume 1, I.3.1, pp. 56–57. Fix two smooth transfer problems, a compatible restriction, and corresponding norm rows in its chart.

`SmoothProblem.row` is the sum of the extended factors times the normalized orbital integrals, with the orbital measures on full centralizers used by the smooth problem. It omits the separate scalar `twistDet`. Given `Data`, `Data.eval` recovers the stable value of the transfer by multiplying this sum by that scalar. To allow a prescribed transversal at one row, the proof updates the family of representatives at that row and applies the matching formula for the updated family.

`RowComparison.factor` uses one common normalization and the relative factor law to identify absolute factors. The pair being compared supplies the required nonemptiness. `extend` applies this on the matching loci. Under `ParabolicOrbitStatement`, `source` identifies the normalized integrals on a common orbit when the lower test function is the indicated constant term. The orbit comparison supplies the measure and discriminant relations.

`RowComparison.lift` constructs an upper transversal from any lower one. Reflection of conjugacy separates the lifts, and coverage follows by composing a conjugator in the Levi with one in the ambient group. Reindexing the upper sum by this injection and applying the two pointwise equalities identifies the sums, also when the transversal is empty. The determinant scalar in `Data.eval` still has to be compared separately.
