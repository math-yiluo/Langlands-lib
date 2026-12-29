# Reduction of twisted holomorphy on the split middle block

`MixedMiddleHolomorphyReductionStatement` isolates the induction in
stages argument in the proof of AGIKMS Proposition 4.5.2. It is an
implication between the three propositions in
[`CoTemperedHalfShift`](CoTemperedHalfShift.md),
[`MixedMiddleFactors`](MixedMiddleFactors.md) and
[`MixedPairInputs`](MixedPairInputs.md).

Write \(P\) for the complementary row, \(R\) for the base row, \(T\)
for the distinguished row and
\(Q=R|\det|^{-1/2}\times R|\det|^{1/2}\). The desired value at
\((0,0)\) acts on the induction of \((P,Q)\) and uses the normalizer
for \((P,T)\), with the order and twist dictated by the pinned pullback.
There are two hypotheses.

* `CoTemperedHalfShiftStatement` gives holomorphy of the ordinary
  normalized exchanges of swapped tempered rows at both half shifts,
  in both directions. After the pullback the two shifted copies of \(R\)
  precede \(P\). Moving \(P\) to the front accounts for the two exchanges.
  The reverse exchanges allow one to recover invertibility from the
  cocycle identity.
* `MixedMiddleFactorsStatement` gives a unit at the origin for the
  quotient of the refined normalizer by the reference normalizer.
  It compares the factors on the slice with the two inner shifts fixed.
  Individual factors may have zeros or poles at the origin.

The conclusion is `MixedMiddleHolomorphyStatement`, including its
quantification over the twisted action on \(Q\). This action enters the
block identifications. The scalar comparison is independent of that choice.

This formulation separates the two analytic inputs used in Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv 2410.13504v3,
proof of Proposition 4.5.2, p. 96. The exchange criterion comes from
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.6.3,
Lemma (ii), p. 622. The scalar comparison is motivated by AGIKMS
Lemma 1.7.3, p. 26. The two hypothesis pages describe the passage
from these results to the row and factor formulations used here.
