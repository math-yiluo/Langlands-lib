# Quotients of normalized factors on rational conjugacy classes

The results using `CycleLabel` or `HasRowDiagrams` require witnesses with the [torus correspondence](../TransferFactor/ToralRelativeStatements.md). In `shift_iff_classRatio` each of the two rows has its own diagram hypothesis.

The regular inversion in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.9 pp. 91–92, compares different rows over a single geometric source class. The character law in I.2.1 p. 28 and the matching rows in I.2.4 pp. 34–35 matter when changing rational representatives. This module derives a function on rational classes from that law.

Fix a regular source point \(p\) and two matching rows \(r,b\) through it. Put \(R_r(q)=\Delta_r(q)/\Delta_r(p)\). For a point \(q\) on the common matching locus, define

\[
  Q_{r,b}([q])=R_r(q)/R_b(q).
\]

`RowAt.relativeFactor_conj` specializes `Factors.law` to unchanged target and central element one. It gives \(R_r(g^{-1}q\alpha(g))=\omega(g)R_r(q)\). This also explains the restriction in `CycleLabel.trivial_omega`. A single absolute `CycleLabel` evaluates \(R_r\) by an inverse character on rational classes. A point and its rational translate represent the same class, so applying the law at \(p\) and cancelling the nonzero value forces \(\omega(g)=1\) for every rational \(g\).

For the two-row expression, the two multipliers cancel. `quotientAt_eq` uses rational conjugacy of representatives of the same cohomology class. `classRatio` takes the representative indexed by the inverse of `classEquiv` for the base row, and `classRatio_apply` gives the displayed formula for every representative. Both normalized factors are nonzero there. `classRatio_mul` cancels an intermediate row. Under `LocalFamily.Compatible`, `classRatio_orbit` uses descent of the normalized factor to show invariance under changing the first row in its orbit.

A `Shift` of the relative bifactor by \(v\) forces the quotient on the corresponding class to equal \(v\). If both rows have `HasRowDiagrams`, their relative root terms are one. Multiplication by the base factor then recovers equality of the pairing terms up to \(v\), proving `shift_iff_classRatio`. These results do not assume triviality of the source character. Multiplicativity of the quotient as a function of the class and realization of all characters still require proof in applications.
