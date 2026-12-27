# Induction of regular stable distributions on the source

The cuspidality argument for the principal datum in James Arthur,
*A stable trace formula III. Proof of the main theorems*, §3,
pp. 38–39, uses vanishing on induced distributions. This module proves a
compatibility needed to apply stable descent to unstable tests. It works
over a nonarchimedean local field of characteristic zero, with the quasi-split
geometrically inner sources of `StableSource`, trivial orbital characters,
coherent measures, and the normalized constant term of `SourceLevi`
for `DescentLaws`.

For a Levi inclusion \(M\subset X\) and a point \(p\) regular in both
spaces, `stable_induction` proves that the pullback of the stable row
at \(p\) by the constant term is the stable row at its image in \(X\).
Each stable row uses coefficient one on a transversal of rational
conjugacy classes in the stable class.

* The ambient regular model has torus centralizer by geometric innerness.
  Regularity passes to geometric conjugates. Thus
  `LeviCoordinates.stable_transversal` identifies the chosen Levi
  transversal with one in the ambient group.
* On a compact test representative, `StableLocalization.same_sum`
  replaces the chosen ambient transversal by this image transversal.
  `LeviCoordinates.corresponds_regular` shows that each Levi
  representative belongs to the common regular set. The normalized
  identity `SourceLevi.eval` then matches the summands under the
  bijection.

`constant_mem_stableKernel` follows by detection on common regular
points in the Levi. Hence `sourceStableConstant` is a well-defined map
of the compact stable quotients. `sourceStableConstant_eval` computes
its regular evaluations, and `induce_mem_stableDual` proves stability of
pullbacks by the invariant constant term.

`InducedDiagram.principal_vanishes` uses the latter fact for the upper
constant terms in `InducedDiagram.induced_principal`. The hypotheses
include the stable descent formula with coefficients `D.e`, stability of
the lower geometric argument for each contributing system, selection of
those systems in the induction domain and `LocalInductionHypotheses`.
The descent argument uses the earlier-triplet clause since a nonzero
coefficient forces strict enlargement of the ambient split component.
The larger-Levi clause in the original triplet is retained. The result
is vanishing of the principal weighted integral on the induced argument
when the given ambient test is unstable.
