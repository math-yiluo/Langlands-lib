# Decomposing and translating stable distributions

`StableLocalizationLaws` states two ingredients of the reduction in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.7.6(ii), p. 406.

* Given a `StableClassParameter`, clopen localization preserves stable
  geometric distributions. Their submodule is the sum over parameter values
  of the stable submodules over the corresponding semisimple fibres. This
  gives a finite decomposition for each distribution. It does not assume
  finite orbit representatives for every fibre.
* For a central element $z$ equipped with `CentralTranslation.Measures`,
  evaluating the translated test in the stable row at $p$ gives the original
  stable orbital sum at $zp$. The transpose carries `stableSourceOver` for
  $O$ into `stableSourceOver` for $zO$.

These assertions separate the use of stable regular orbital sums from the
weighted integral expansion in III.7.6. The first uses the fact that the
clopen indicator is constant on each stable regular class. The second uses
compatibility of the centralizer measures under translation and independence
of the rational representatives for the stable sum.
