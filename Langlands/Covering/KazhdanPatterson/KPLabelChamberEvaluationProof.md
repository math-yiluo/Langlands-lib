# Proof of evaluation from constant terms

`kpLabelChamberEvaluation` takes the atlas in `kpArchimedeanTestExtension`. For a fixed joint level, `kpJointLevelSubgroup` shows that its image in the cover is a finite level. Extend the manifold test at that level using the cover Haar measure. Acting on a joint fixed vector gives a right level-invariant orbit map, so its archimedean integral agrees with `kpTraceCoverIntegral` against this single extended test. The common degree in `exists_traceSmooth` therefore applies simultaneously to all these outputs.

Each output lies in the closed invariant label space by integration, with the zero value of the total integral covering the nonintegrable case. Finite translations are linear isometries, so they pass through the integral. Since the finite and pure archimedean images commute, the output still satisfies the original joint fixed condition.

Apply the hypothesized bound to the selected constant term of its smooth representative. The remainder is bounded by `TraceChamber.bounded_sub_mainTerm`, and the lower bound of one on the absolute values of the majorants absorbs this additional constant. `kpLabelManifoldGrowth` gives the asserted evaluations.
