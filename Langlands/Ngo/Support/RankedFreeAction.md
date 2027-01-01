# From polarized cap generators to freeness on supports

`RankedFreeActionStatement` isolates the descending induction in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.6–7.7 (pp. 126–131), used for Proposition 7.4.10 (p. 121). It takes the number of generators at each support as input so that the argument is independent of the choice of a function measuring the affine dimension.

Work over a finite or geometric field with \(\ell\) invertible, on an irreducible finite type scheme of dimension \(b\) with Noetherian underlying space. Let \(C\) be a retract of a complex \(A\) with split perverse degrees. Assume `VanishingSteps` for \(C\). A morphism \(c:H\otimes A\to A\) commutes with the projector onto \(C\). Use one alternating pairing on ordinary degree \(-1\) of \(H\).

Consider the supports of simple perverse factors of \(C\) meeting the image of a morphism \(j\). For each such support \(Z_i\), fix its generic point \(x_i\), dimension \(z_i\) and a natural number \(\delta_i\). The local hypotheses are as follows.

* At \(x_i\), `HasShiftedCapChart` supplies a strictly henselian local chart with the boundary test for simple retracts in shift \(-z_i\). `HasRankedCapModelAt` gives the cap model for a polarized radical quotient of dimension \(2(d-\delta_i)\), with natural number subtraction.
* For strict inclusions, `HasWeightedGenericColumns` assumes a comparison of the larger support summand on a strictly henselian local scheme, together with a weight comparison for its affine action in perverse coordinates. This includes an affine factor of weights at most \(-2\) and pure columns of weights \(w+n\).

The conclusion is `FreeSupportAction` on every \(Z_i\). It gives a nonzero free exterior module with a spanning family of graded subspaces identified with ordinary degree \(-z_i\) stalks of perverse retracts on that support. The exterior generators lower the perverse index by one. The conclusion requires a point of the support, while the input comparisons are at its generic point.
