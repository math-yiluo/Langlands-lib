# Averaging the product measures at a repeated lift

This is a measure comparison for the stable subtraction in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.3–5.4 and 6.3. It uses the positive subgroup of the torus in the normalization of §§2.8 and 4.4.

For a regular argument with `FullTwists` data, `ProductMeasures` gives an affine torus \(T\), choices of refined tori at each twist and local `TorusProductHaar` comparisons from the center and upper stabilizer to \(T\). Write \(dt_y\) for the target measure at twist \(y\). The comparisons include a power inverse of degree prime to the residue characteristic and local compatibility with the two compact-unit measures.

`mean` forms the measure \(n^{-1}\sum_y dt_y\). `mean_apply` computes it on any set. `mean_of_constant` uses \(n>0\) to recover the original measure when all the \(dt_y\) coincide. On the positive subgroup \(T^+\), `positive` proves

\[
 \mathrm{mean}(T^+)
   =\frac1n\sum_y\big(c(Z_y)c(U_y)\big)^{-1}
   = f b,
\]

where \(c\) denotes compact order, \(f\) the full twist factor and \(b\) the original positive subgroup mass. The first equality uses each local product comparison independently. The second is `FullTwists.factor_positive`. Thus the argument permits distinct masses at different twists.

`ProductRow` requires the actual Lie stabilizer measures to be induced by the mean via torus identifications. Its `positive` theorem transports the formula to each class. `ProductTower` relates the two stable recursion trees, with these row presentations, class equivalences and vertex charts on related nodes. It also requires the Hausdorff, second countable and right invariance conditions on the first group. For equal original positive masses, `transport` applies `volumeChartOfPositive` to the two row formulas to obtain the quotient measure comparison.

`ProductLink` specifies the inner Levi bijection, determinant and relative index comparisons, and the tower data at nonzero determinants. `haar` constructs `CompactLieData.HaarLink` with the two computed factors. No choice of an inner tower comparison is needed at a zero determinant.
