# The pinned correction at one exceptional root pair

This local calculation isolates the nonunit factor relevant to the two
simple cases of Halleck-Dubé, Lemmas 16.20 and 16.21 (pp. 158–160).
It follows from the inversion formula in `PinnedCellCorrection` and the
integrality calculations in `IntegralUnitSteps`.

Suppose the local Lie family is integral and the Levi has a toral model.
Let \(Z\) represent the regular parameter of the pinned point. Assume
`ToralPoint.OnePair` with exceptional root \(i\) of order \(d>0\).
`LocalLieFamily.singleRootDefect` produces a single diagonalizer \(g\),
a regular Cartan point \(z\) with coordinates given by \(Z\), and a
positive root \(a\) in the Levi pinning. The predicate
`LocalLevi.PositiveException` says that \(s=a(z)\) is one of
\(\pm Z(i)\), that its valuation is nonzero, and that every root
outside \(\{a,-a\}\) has valuation zero at \(z\). Inertia elements fixing
all the coordinates of \(Z\) fix \(g\). For every Galois element \(\sigma\),
\[
 g\sigma(g)^{-1}\in E(\sigma)\,\mathcal M(\mathcal O_{F^{\rm sep}}),
 \qquad E(\sigma)=
 \begin{cases}
  1 & \sigma(s)=s,\\
  a^\vee(s) & \sigma(s)\ne s.
 \end{cases}
\]
Here `LocalLevi.exceptionalFactor` uses the inclusion of the pinned torus
and the base change equivalence. The integral subgroup is `modelPoints`
for the given Levi model. The formula specifies the order of the two factors.

The proof transports the pair to the pinned indices and chooses the
positive member. The preimage of that member under the corrected Galois
permutation has nonzero valuation by Galois invariance. Thus it is the
positive member or its opposite. The pinned Galois permutation preserves
positivity, so the preimage is negative exactly when the member occurs in
the Weyl inversion set. Since the value is nonzero and two is invertible
by the Levi Weyl order condition, this happens exactly when the Galois
element moves the value. Remove this factor from the commutative product
when it occurs. Each remaining coroot is evaluated at a unit, and each
simple lift in the reduced word is an integral pinned representative.
Multiplying these integral elements gives the stated coset containment.
The calculation does not evaluate the number of integral orbits.
