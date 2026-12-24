# Geometric induction at a finite place

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.5, p. 1164, has two local hypotheses. Write
\[
 I^{\tilde H,\mathcal E}_{\tilde R}(\gamma,f)
    = I^{\tilde H}_{\tilde R}(\omega,\gamma,f)
\]
for the comparison, with \(f\in I(\tilde H,\omega)\). The left hand side
is `C.E.integral C.stable`, the right hand side `C.invariant.integral`.
`P` selects the systems of comparison data under consideration as in
`Weighted.ComparisonAssertion`. It must include all the relevant systems
when applying the statement to the full family.

* `Proper (RegularAssertion P) G` takes every proper Levi \(\tilde H\)
  of \(\tilde G\) and every Levi \(\tilde R\) of \(\tilde H\). Properness
  means the group inclusion is not an isomorphism. `SourceRestriction`
  identifies the character with the restriction of the ambient one.
* `Fixed (RegularAssertion P) t L` takes \(\tilde H=\tilde G\) and every
  \(\tilde R\) strictly containing the fixed \(\tilde M\) of `L`.
  Containment is tested on the images of the twisted charts in the same
  ambient space, as in `Weighted.LocalInductionHypotheses`.

In both clauses `RegularInput` uses the linear distribution version of
regular semisimple support in \(\tilde R\). There are finitely many
rational orbits and the neutral centralizers are tori. This condition
imposes neither commutativity of the full centralizer nor regularity in
\(\tilde H\). On the smaller support `regularGeom` both spaces have
strong regularity. `RegularSteps` isolates the conclusion needed there
from X.3.5, p. 1165, on all tests. Its proof, including removal of the
exceptional-set restriction, is a separate input.

X.7.1, p. 1225, uses `Proper (ComparisonAssertion P) G` and
`Fixed (ComparisonAssertion P) t L` at each finite place. These compare
on all geometric distributions. The test and distribution Haar lines
are those of `Weighted.MeasuredAgreement`. `SourceStabilityLaws` passes
to the coordinates for the chosen Haar measures, in which the equality
above has coefficient one. This module concerns the local geometric
hypotheses at a single finite place. The spectral hypothesis of X.5.10
and the archimedean hypotheses are separate.

`SingularPassage` names the input from Chapters II–V recalled in X.7.7,
p. 1237. Its outer hypothesis `Earlier` uses the triplet order of II.1.1
and is separate from `Proper`. The first clause of `Statement` obtains
this passage from the local weighted stabilization result
`Weighted.TransferFibresLaws` (vol. 1, III.7.4(ii), pp. 401–405), given
`Developments`. The latter requires the equisingular expansion and the
comparison expansions for each nonzero individual transfer on a stable
semisimple fibre.

The remaining clauses compare the three support domains and perform
induction above a fixed Levi. `ChartsAbove` requires that a strictly
larger image either fills the ambient space or is represented by an
intermediate Levi with both inclusions. The finite list in
`InvariantInputs` then suffices even if many charts represent one image.
The regular hypothesis for strict enlargements upgrades to the full one.
With full proper comparison and the regular steps, the conclusion also
covers the initial Levi.
