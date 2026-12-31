# Comparing weighted orbital densities on the covering sheets

`CoverDensityLaws` isolates the orbital integrand comparison of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.3.3, pp. 348–350. It permits the quotient presentations, points
and weights upstairs to be indexed by the Levi representatives \(u\in U\).
This accommodates the use of a different compact subgroup for each term.

The target subgroup \(T\) is the image of a Levi subgroup \(H\) containing
the central factor. Here \(H\) and the subgroups \(P_u\) upstairs need only
fix the indicated points. `CommonSheets` requires the star quotient measures
to push forward under the identity on representatives to a common quotient
measure. This measure in turn maps by \(x\mapsto q(x)i(u)\) to the restriction
of the ambient quotient measure to the corresponding sheet.

Suppose the star points lie in the conjugation-invariant open set and map
to \(p\). The test indexed by \(u\) must agree there with the restriction
of the conjugate of the target test. The real quotient weights must agree
on corresponding representatives. Assume absolute convergence of the
ambient density with trivial character. Then the weighted integral at
\(p\), multiplied by \(c\) and divided by the Levi double-class number,
is the average of the star integrals with coefficients \(\omega(i(u))b_u\),
where \(b_u=c\) on \(U\). In the application these equalities of scalars
express the discriminant comparison. The `weightedOrbit` convention
includes vanishing for a character nontrivial on \(T\).
