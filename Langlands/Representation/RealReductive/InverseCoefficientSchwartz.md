# Schwartz estimates for a normalized inverse coefficient

`RealReductiveGroup.schwartzSpace_normalizedInverseCoefficient` derives
Schwartz membership of the normalized inverse coefficient from the
order-zero estimates in `DiscreteSeriesCoefficientDecayStatement`.
Admissibility identifies the \(K\)-finite vectors with the
Harish-Chandra space and supplies their smoothness.

Unitarity on `⁰G` expresses the inverse coefficient as the formal
degree times a conjugate matrix coefficient. Along \(g\exp(tX)\),
the invariant derivative differentiates the second vector in this
coefficient. Along \(\exp(tX)g\), unitarity moves \(\exp(-tX)\)
onto the first vector. Both derived vectors belong to the
Harish-Chandra space. Induction on the two derivative words gives
another conjugate \(K\)-finite coefficient at each order. Conjugation
preserves its absolute value, so the order-zero estimate bounds
each seminorm. The result follows by the scalar closure of the
Schwartz space.

Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966),
Lemma 65 and Corollary 1, p. 77, give the motivating square-integrable
coefficient estimates in the semisimple case.
