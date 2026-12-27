# Compact representatives with central character on the source Levi

In §3 of James Arthur, *A stable trace formula III. Proof of the main
theorems*, pp. 28–30 and 37–39, the ordinary and principal stable orbital
functions on the local Levi have central character. The compact
modifications have compact support modulo the centre. This module proves
the step from an orbital class on a section of the heights to an actual
test function with those properties.

`SourceCentre M` specifies a subgroup \(Z\) of the rational central
points, compatible centralizer measures for its translations, a smooth
unitary character \(\zeta\) and compact fibres of the height map on \(Z\).
`tests` consists of central almost compact tests and `compactTests`
imposes compact support modulo \(Z\). The maps `includeCompact` and
`values` give the inclusion and the class in the almost compact source
quotient. `eval_values` computes a regular value there by applying the
compact orbital row to the single slice at the height of the point.

`Compatible` asks that the regular rows intertwine translation of
invariant classes with translation of their points. `ordinary_compatible`
uses the change of variables for measured orbital integrals.
`stable_compatible` uses the stable localization laws. The two height
arguments of the indicator of a slice change by the same summand under
translation. Consequently `equivariant` gives the factor
\(\zeta(z)^{-1}\) on translating the point by \(z\).

`RegularData J b` specifies the same transformation rule for prescribed
values on a translation invariant set \(J\) of regular points.
`realize_compact` assumes a section \(T\) of the central height translations
and a compact orbital class realizing \(b\) on the part of \(J\) with
heights in \(T\). It produces a single member of `compactTests` realizing
\(b\) throughout \(J\).

The proof lifts the class to a Schwartz–Bruhat function. `average` takes
the mean of its distinct character-twisted translates by elements of
height zero. The orbit is finite by compactness of that subgroup,
smoothness and local constancy. Translation compatibility and the rule for
\(b\) give the same required values for every summand. The mean is fixed
under the twists and hence admits the extension of `LocalCentralSection`.
`eval_on_section` compares slices there. Bringing each point to the
section and cancelling the common nonzero character factor finishes the
proof. The compact class on the section and the equivariance of the
prescribed data are hypotheses of this result.
