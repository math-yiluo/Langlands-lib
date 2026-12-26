# Fixed-label separation in relative rank one

`HasOneSimpleRoot F G` means that some maximal split torus and generic
cocharacter give a singleton set of simple relative roots. This concerns
the relative root system. The split centre may have positive dimension.

`RankOneFixedStatement` gives the following specialization of the discrete
term of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.5.1, pp. 1204–1206.

* Given any `ProperFamily` in this rank, the canonical quotient of every
  inducing Levi is compact. For suitable proper induction inputs and finite
  index structures, `SeparatesAtEveryLabel` holds. In particular the
  height-zero coefficient for each restricted tensor test is the selected
  compression trace plus the orbit-weighted proper traces. This includes
  the identification with the integrated proper sum.
* Over any number field, \(GL_2\) has one simple relative root. The ordinary
  and pinned data admit such families with common Iwasawa data, Levi groups,
  source parabolics and untwisted source actions. Both satisfy separation at
  every label.

The geometric reason for the specialization is that every proper rational
parabolic is minimal. Its Levi has a central maximal split torus, so the
compactness criterion `AdelicSiegelFactors.centralSplitCompactQuotient` and
`canonicalDiscreteTraceClass_of_compact` supply the estimates needed in
`FixedSeparationStatement`. This is a fixed-label assertion and does not
require an estimate over the full ambient discrete spectrum.
