# Comparison of the proper spectral terms

Mœglin–Waldspurger, *Stabilisation de la formule des traces (tordue)*,
vol. II, X.5.8–X.5.11, pp. 1217–1219, compare the proper terms twice.
`AdelicProperComparisonStatement` isolates the common argument at a
single test, keeping the two different induction hypotheses separate.

## Spectral expansions

`ProperExpansion` packages a finite list of proper twisted Levis and a
triplet presentation. The ambient endoscopic data have indices $j$ and
global weights $z_j$. The relevant triplet series over a Levi $M$ are
identified with the entries of `AdelicProperLevi`, with their prescribed
weights. `f` gives the values on the triplet classes. `expands` assumes
their expansion at each relevant series parameter, first summing the
source pairs at each target label and then summing those labels.

The statement assumes `TripletDescentStatement` from VI.6.5, pp. 708–710.
`LocalComparison` supplies the individual weighted character comparisons
from X.4.9, pp. 1201–1202. It also supplies expansions for the nonrelevant
series and vanishing of their central sums on individual inputs.

## Two uses

* In X.5.8 the ambient test has zero stable orbital integrals. `Inner`
  requires the proper family, lower stability at every relevant Levi
  label, the formula subtracting the identity Levi correction from the
  invariant evaluation on the stable part, and vanishing of the resulting
  stable weighted evaluation given lower stability.
* In X.5.11 `SpectralInduction` requires the full family and equality
  of the projected coefficients with the endoscopic coefficients at
  every relevant label of every proper Levi.

The test enters through the supplied scalar evaluations and expansions.
In either case the conclusion identifies `ordinary` with `contribution`
at every label, gives summability of `ordinary` for each Levi, and yields

$$
\sum_M |W(M)|^{-1}\sum_l \operatorname{ordinary}_M(l)
  = \sum_j z_j\,\operatorname{endoscopic}(j).
$$

Here $|W(M)|$ denotes the relative order `weyl`, and `endoscopic` includes
the inverse relative Weyl orders on the endoscopic side. This is the
proper part of the comparison. The discrete term is excluded on both sides.
