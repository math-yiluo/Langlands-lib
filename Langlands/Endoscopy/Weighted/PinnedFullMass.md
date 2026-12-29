# Compact mass at a twist in the full derived cover

This calculation tracks the torus measure of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146, in the class refinement of §§5.3–5.4. The matching can take place in the preimage of a proper Levi in the full derived cover.

Fix an exponential position `A` at a surviving twist, a finite set of original class labels and ambient integrals `W`. `CoverTori` records one refined class, algebraic tori representing its lower and upper Lie stabilizers, and an integral central product with its power data. `exists_at` constructs these choices at any refinement by regularity and `power_reduction` under the inherited group bound. The base representative and the identity transporter give a refinement. `twistRatio_positive` follows from positivity of the base class mass.

For a pinning chart, `compact_image_of_chart` compares the images of the largest compact subgroups of two lower stabilizers modulo the rational covering image. The coordinates identify both stabilizers inside the same group. Its inclusion into the ambient centralizer is a topological embedding. The projection kills the smaller covering image, so `projected_equiv` transports the two stabilizers compatibly with this projection. The induced ambient isomorphism carries the largest compact subgroup onto the largest compact subgroup. `classRatio_of_chart` then follows by `ClassChart.classMass_congr`.

For `R : A.FullTransfer`, write \(V\) and \(U\) for the lower and upper tori, \(Z\) for the central torus of the reduction, and \(c\) for the index of the positive subgroup in the largest compact subgroup. `FullTransfer.ratio_orders` applies `classMass_orders` to obtain

\[
 A.\mathrm{twistRatio}(W)=\frac{c(Z)c(U)}{c(V)}.
\]

Under neutral conjugacy, `combined_mass` uses `ClassChart.unitMass_eq` to identify the unit mass in the combined presentation with this same twist ratio for every refined label. The argument permits ramified stabilizers and does not require equality of masses across different twists.
