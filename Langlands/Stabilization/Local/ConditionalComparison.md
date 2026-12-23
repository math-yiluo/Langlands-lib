# Conditional comparison of compact theta and compact weighted integrals

`LinkPair.ConditionalComparisonStatement` formalizes the conditional argument
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.4.3, pp. 973–974. For fixed Levi data and a geometric family `Γ`, the
additional hypothesis `D.Stabilized` is VIII.4.3(1), equality of the original
endoscopic and ordinary weighted integrals at the ambient group on all
compact inputs and all distributions in `Γ`. The conclusions are
\[
 {}^c\theta_M^{G,\mathcal E}={}^c\theta_M^G,\qquad
 {}^c I_M^{G,\mathcal E}={}^c I_M^G
\]
as maps, as in VIII.3.8–9, pp. 968–969. The second equality is on `Γ`. In
the general application these are the allowed strongly regular distributions.
The wider application to the quasisplit inner case would use II.1.16(ii)
and the corresponding geometric data for arbitrary distributions.

## Inputs to the comparison

* `LinkPair` and `Support` specify the two links, the inductions at the two
  ends, compact bounds and detection by height as in `WeightedDifference`.
  The finite-height criterion `OrbitalChart.CompactClassStatement` is used
  for compactness of the theta difference.
* `Descent` expresses the proper constant terms after testing by orbital
  functionals indexed by `J`. The two expansions have the common coefficients
  $d_R^G(M,L)$ of VIII.1.6 and VIII.3.5. Inductive agreement is required only
  at nonzero coefficients. In the application the tested terms detect
  cuspidality.
* `Elliptic` supplies regularity of traces of compact classes, their
  comparison when the class lifts the difference, and separation on classes
  with zero proper constant terms, as used on p. 974. The separation input
  is the implication from zero elliptic traces at the trivial twist.
  `Schwartz.CuspidalSeparationStatement` supplies the Fourier argument that
  passes from zero chamber sums to separation.

## Traces on common contours

`TraceDifference` describes the comparison at each elliptic representation.
Two functions on the complex torus, representing the traces of the ordinary
and endoscopic theta values, have the vanishing properties of VIII.1.8 and
VIII.3.7, respectively. The compact trace agrees with their difference off
a finite list of coroot hyperplanes. `CommonShiftStatement` yields one system
of contours giving zero chamber sum for the compact trace. It uses symmetry
of the root set and fullness of the lattice. Values assigned at poles need
no compatibility. The main comparison also requires the chamber weights to
form a partition of unity.
