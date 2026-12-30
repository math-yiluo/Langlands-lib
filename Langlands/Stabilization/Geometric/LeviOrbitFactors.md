# Counting ordinary orbits under a Levi embedding

Arthur, *A stable trace formula I*, §1, pp. 16–22, uses the sum of ordinary
orbital integrals in (1.6) and induction in (1.7). To compare these operations
one needs to know which ordinary terms on the ambient side occur. The following
criterion deals with that question for an injective correspondence of orbits.

Let \(m:M\to G\) be a global Levi embedding over a number field, and take a
finite set \(V\) containing the archimedean places. Let \(\delta,\epsilon\)
be regular stable classes for the respective central data. Suppose an injection
\(\varphi\) between their sets of ordinary orbits sends each orbit \(b\) to
an orbit containing the pointwise image of **every** lift in \(b\).

At \(w\in V\), let \(B_w(\delta)\) be the finite set of distinct projections
of the ordinary orbits of \(\delta\) to \(w\), and similarly for \(\epsilon\).
`LeviOrbitFactorsStatement` asserts that there is a unique family of injections
\(\psi_w:B_w(\delta)\to B_w(\epsilon)\) satisfying
\[
  \operatorname{pr}_w(\varphi b)=\psi_w(\operatorname{pr}_w b).
\]
Thus \(\#B_w(\delta)\leq\#B_w(\epsilon)\) at each place. The map \(\varphi\)
is onto if and only if equality holds at every place.

This is a deduction from the product description `RegularOrbit.boxEquiv` in
`FrameHeights` and the placewise action on points. It assumes the injection
and leaves the comparison of the measures on matched orbits open.
