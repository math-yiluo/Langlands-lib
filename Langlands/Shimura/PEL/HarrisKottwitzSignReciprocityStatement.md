# Sign reciprocity for the Harris centralizers

`HarrisKottwitzSignReciprocityStatement` groups the unitary sign product formula with its applications to Kottwitz's point count and to Lemma 4.1. In both applications the group of similitudes has common rational multiplier. Its adjoint group comes from the adjoint groups of the unitary factors by Weil restriction. At a rational place, decomposing the Weil restriction into the local factors over that place gives the product of their signs. This uses the adjoint invariance, product rule and Weil restriction rule of Kottwitz, *Sign changes in harmonic analysis on reductive groups* (1983), p. 297. The unitary product formula uses the actual signatures at the real places and contributes one at each complex place.

## Globalized point-count centralizer

`TripleOrbitalData.HasGlobalCompactInnerForm` supplies an inner form of the actual rational centralizer. Its finite localizations are the ordinary away centralizers and the twisted centralizer at `p`. The real adjoint quotient has split rank zero, expressing compactness of the adjoint real group. The globalization in Kottwitz, *Shimura varieties and λ-adic representations* (1990), §3, pp. 171–172, applies when the invariant of the triple is trivial. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties* (1992), p. 662, uses condition (c) and Lemma 2 for this application. The globalization is a hypothesis of the sign statement.

`HarrisKottwitzPointCountSignStatement` asserts that `TripleOrbitalData.sign` of such an elliptic triple is one. The finite factors use the two kinds of local centralizers in the globalization. The actual compact real signatures give `KottwitzReal.compactFormSign`. These signs give the product in Kottwitz (1990), §4, p. 174, and in Kottwitz (1992), equation (5.1).

## Rational semisimple centralizer

`HarrisKottwitzRationalCentralizerSignStatement` uses the ordinary centralizer of the diagonal rational point from a semisimple similitude in the division algebra. The generated centre field is `D.similitudeSubfield γ`, and the centralizer algebra with involution is `D.similitudeCentralizerAlgebra γ hD` over `D.similitudeSubfieldFixed γ hD`. It asserts that `FiniteOrbitalMeasures.sign` times the actual `KottwitzReal.centralizerSign` is one. The real sign includes the actual signature term for each real block. This applies Kottwitz's product formula to the rational centralizers entering Kottwitz (1992), Lemma 4.1, p. 660.
