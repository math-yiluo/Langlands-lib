# From compact evaluation to the trace on a face

`faceEvaluation` first uses the ambient level bound of `pointwiseTrace`. For
any ambient open level `K`, the condition
\[
 k^{-1} i_L(y) k \in K
\]
holds near `y = 1` uniformly in the outer compact variable `k` by the tube
lemma. Intersect this neighborhood with the locus where the locally constant
outer root equals its value at one. Van Dantzig's theorem gives an open inner
level in the intersection.

`FaceEvaluation.maps` unpacks a zero-twist composite section into an inner
section using `StageNormalization.unpack_mem`. The normalization is supplied
by `compositeRadical` and `StageNormalization.of_roots`. The two neighborhood
conditions give invariance under any finer inner level. The inner fixed block
therefore contains the image, and a linear left inverse of its inclusion gives
the maps `q(k)`.

At a unitary parameter `s`, use `inducedTemperedConstituents` with
`normalizedExponentAnalyticTempered` to form the intermediate tempered
representation on the actual compact model of the inner induction. Its
identification with sections at `s` respects translation and the twisted
origin by the induction laws. `twistedStages` gives an equivalence `A` from
outer sections to composite sections, carrying integrated actions to one
another. `FaceEvaluation.pull_fixed` uses equivariance and the compact level
hypothesis to show that the composite inclusion pulled back by `A` parametrizes
the full outer fixed space.

For `y` in the inner compact subgroup, `i_L(y) k` is in the common compact
subgroup. Evaluating the stages identity there and applying outer covariance
recovers exactly the normalized restriction formula. Compact restriction
determines the inner section, so the maps `q(k)` above compute evaluation in
the intermediate representation. Apply `pointwiseTrace` with inclusion
`A⁻¹ i` and factor `U A`. Their compression is `U i`, giving the desired trace
against the twisted normalized constant term.
