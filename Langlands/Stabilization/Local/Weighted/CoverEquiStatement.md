# Equisingular weighted orbital integrals under a central covering

`CoverEquiLaws` gives the equisingular calculation on an orbital generator
in the lemma of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.3.3, pp. 348–350. The integrals are the actual
`ParabolicHeights.equisingularJ` of II.1.2. They use the discriminant of
the semisimple part and the neutral centralizer of the full point.

Let \(p\) belong to the star Levi neighborhood and let \(H\) model the
centralizer of its image in the Levi. Write \(d\) for the double-class
number computed with the neutral points of \(H\). The ambient integral at
the image of \(p\), divided by \(d\), equals the average over Levi
representatives \(u\) of the star integrals at \(p\) with coefficients
\(\omega(i(u))\). The inverse factor is the normalization in the image
of a measured orbital generator in `CoverGeneratorLaws`. The formula here
concerns those numerical integrals.

Both groups have equisingularity data. The hypotheses specify the Levi
passage, the identification of the ambient neutral centralizer with the
image of the Levi one, containment of the central factor, the comparison
of quotient measures in `CommonSheets` and equality of discriminant
factors. For each representative the star parabolics have the indicated
point embedding and use `IwasawaMatch` for the change of compact subgroup
and relative Haar measure. The Schwartz–Bruhat tests upstairs need only
agree on the invariant open set with the conjugated restrictions of the
target test. Absolute convergence and equality of the weights are derived
in this setting.
