# The induced fibre at a translated unipotent class

Arthur, *A stable trace formula III*, §3, pp. 27–28, describes the
parabolic part of the unipotent basis by induction from elliptic
elements of proper Levis. Its central translates define the test
restriction with subscript zero. The module identifies the corresponding
span in `LocalTestDomain` with `Ordinary.Local.parabolicFibre` for the
Levis of a given `TranslatedUnipotent.InductionTable` \(I\). It assumes
the basis and induction identities of the table.

Fix \(z\) and a lower Levi indexed by \(p\). Write \(U\) for the ambient
germ centre, \(D\) for the lower one and \(j\) for the Levi chart.
`pullbackParameter` is the ambient parameter composed with \(j\).
This is the parameter used in the definition of `parabolicFibre`.
The lower germ centre has its own parameter. The following arguments
compare the resulting spaces of distributions.

* `pullback_jordan` uses the Jordan decomposition from \(D\).
  The chart sends a semisimple point to an ambient semisimple point.
  It respects conjugation and left translation, and the underlying
  group morphism preserves unipotence. Thus the constancy property
  for \(U\) applies to the image of the commuting unipotent factor.
* For semisimple \(s\), `pullback_fibre` identifies membership in the
  fibre of \(D\) with the condition that \(j(s)\) have parameter
  \(U.c\). Both semisimple fibres are singletons and the chart is
  injective and carries the lower lift to the upper lift.
* Using the orbit representatives of \(D\), `sourceOver_eq` now
  identifies its distribution space with distributions supported over
  the singleton \(\{U.c\}\) for the pullback. Decomposing support over
  this singleton and applying `GermCentre.distributions_eq` for the
  lower parameter gives `geometricAt_pullback`. The equality compares
  geometric distribution spaces without identifying their filters.

Taking the sum of images under the dual constant terms, `parabolicFibre_eq`
then follows from `spansInduced` with the identity on orbital classes.
Finally `parabolicFibre_zero` observes that evaluation at the orbital
class of any test in `zeroSpace` vanishes on each parabolic basis label,
hence on this entire induced fibre.
