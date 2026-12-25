# Factoring the ambient height through orbital integration

`orbitalHeight` proves `OrbitalHeightStatement` for the formulas of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2 and II.1.5. The calculation gives the individual height multipliers
used in the cutoff argument of V.1.3.

The invariant rational characters satisfy
\(\chi_i(\theta(x))=\chi_i(x)\) by compatibility of evaluation with
restriction. Thus evaluation at \(x^{-1}u\theta(x)\) gives \(\chi_i(u)\).
Continuity of evaluation into the units, followed by the logarithm of
the nonzero absolute value, proves continuity of every height coordinate.

If two tests on a twisted space differ by a fixed scalar on a particular
twisted class, then their `weightedOrbit` functions on the left quotient
differ by the same scalar. This follows on representatives when the
character kills the subgroup, and both functions vanish otherwise.
On the Levi, `LeviChart.point_conj` allows this argument with the restricted
ambient height. On the ambient group, the volume weight and discriminant
are unchanged when the test is multiplied. Linearity with respect to a
constant multiplier in the Bochner integral gives the equisingular formula.

For a fixed perturbation \(u\), all the Levi terms use the same point
\(\iota(\exp(u)p)\). The calculation therefore extracts
\(k(u)=b(H(\iota(\exp(u)p)))\) from the whole sum, independently of the
correction family. Continuity of the perturbation, of the Levi embedding
on real points, of the height, and of \(b\) gives \(k(u)\to b(H(\iota(p)))\).
The regular approach is nontrivial by density of the complement of the
nonzero root hyperplanes. Multiplying limits and identifying `limUnder`
with the resulting limit gives the claimed scalar for each convergent
formula.
