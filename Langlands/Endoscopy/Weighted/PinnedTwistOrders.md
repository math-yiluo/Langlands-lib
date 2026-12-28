# The twist average in torus orders

The compact torus factor from Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146, enters the quotient measure in the descent sum of §5.4. Here `PinnedStandardFamily` uses the convention of mass one on the largest compact subgroups of the barred Lie stabilizers. The computation below tracks the conversion from this convention to the measures on the covering groups.

For each surviving twist \(y\), `TwistTori` records one refined class, the lower and upper tori representing its Lie centralizers, and the central product for the integral covering model. `exists_at` realizes the data at any refined class by regularity and the inherited prime bound. For existence of a class, use the shifted base point, choose its representative and take the identity transporter.

Write \(c(T)\) for the index of the positive subgroup in the largest compact subgroup of \(T(F)\). For the lower torus \(V_y\), the upper torus \(W_y\) and the central torus \(Z_y\), `ratio` gives the compact mass \(c(Z_y)c(W_y)/c(V_y)\). The proof first moves from the twist ratio to the chosen unrefined class by `classRatio_eq`, then applies `classMass_orders` at the selected refinement. Consequently the reciprocal `weight` is independent of all these choices.

With \(n\) twists and ordinary barred Lie sum \(J\), `transferred_orders` proves that the transferred group sum is

\[
 \left(\frac1n\sum_y\frac{c(V_y)}{c(Z_y)c(W_y)}\right)J.
\]

This substitutes the computed reciprocal volumes in the twist average. The formula allows different orders at different twists.
