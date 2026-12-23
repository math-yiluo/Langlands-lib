# Hyperspecial tests from tame compact reductions

This is the specialization of the normalizer comparison of `FacetInitial`
and the common reduction of `FacetModel` to the two hyperspecial tests
in the introduction to Waldspurger, *Changement de caractéristique et
intégrales orbitales pondérées*. The identity corrections come from
retaining the pinned torus in the descent of §§1.1–1.5. The use of the
split origin and its finite grade follows the model of Waldspurger,
*Endoscopie et changement de caractéristique*, §§2.1–2.3.

[FacetTestPair](FacetTestPair.md) gives the alignment of the pinnings
and the comparison `TestPinning.realizesTest` for each full reduction.

`TestPinning.common_of_tame` works with any expansions from the same words
realizing one transport. It assumes the bounds and both integral models,
their three comparisons, `DescentStatement` on each side and
`TameCommonModelStatement`. Descent supplies both sets of coordinates and
finiteness of the zero grade. The words give the common normalization.
All root values at zero have denominator one, so the tame model statement
applies. Both full reductions in the common model realize the tests.
The same denominator computation gives the grading, and the special position
on the first side supplies the maximal split torus. The common grading
thus has both nilpotent support properties and the split comparison.
