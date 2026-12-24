# Reduction of the rationality of strongly regular Galois-stable classes

This module proves `StronglyRegularStableClassRationalReductionStatement` (module `Langlands.Stabilization.Elliptic.StableClassRationalSteps`) as the theorem `stronglyRegularStableClassRationalReduction`. The statement says that `BorelTorusCosetLiftStatement` and `BorelTorusCosetRationalStatement` together imply `StronglyRegularStableClassRationalStatement`. This is the last step of Case 2 of the proof of Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), Theorem 4.1, printed p. 793.

The module imports only `Langlands.Stabilization.Elliptic.StableClassRationalSteps`.

## Proof

Let $G$ be quasi-split over a number field $F$ with simply connected derived groups, $a$ a `Choice` of $G$, and $y \in G(\bar F)$ a point whose centralizer is represented by the base change of `a.inclusion` (the inclusion of the maximal torus of $a$) and whose class is Galois stable.

1. `BorelTorusCosetLiftStatement`, applied to $y$, gives a field-defined Borel pair $i : B \to G$, $j : T \to G$, a rational point $t \in T(F)$ and $x \in D(\bar F)$ with $y = j(t) \cdot d(x)$, where $d$ is `a.derivedInclusion`.
2. `BorelTorusCosetRationalStatement`, applied to this Borel pair, $t$, $x$ and $y$ with the two hypotheses on $y$, gives $n \in D(F)$ and $g \in G(\bar F)$ with $g\, y\, g^{-1}$ equal to the base change of $j(t) \cdot d(n)$.
3. The rational point $\gamma_0 = j(t) \cdot d(n)$ of $G$ and the point $g$ satisfy the conclusion of `StronglyRegularStableClassRationalStatement`. The equation of step 2 is that conclusion verbatim.
