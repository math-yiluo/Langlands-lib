# Proof of the reduction to stable fibres

The theorem `transferFibresLaws` proves `TransferFibresLaws` of the module
`TransferFibresStatement`. The argument implements the two uses of linearity
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.7.4, p. 404, and the specialization in III.7.5, p. 405. It uses
`centralComparisonLaws` (module `CentralComparisonProof`) for the comparison
itself, and `weightedFamilySum_single` and `endoscopicIntegral_transfer`
(module `WeightedQuotientProof`) for the single-entry computations.

## Decomposition of the stable geometric submodule

For `D : StableFibres Y` and a value `c`, the supplied rational orbit
representatives `D.reps c` and the Jordan hypothesis give, by
`JordanParameter.finiteOrbits`, finitely many rational orbits on the Jordan
fibre over `{c}`. The identity `geom_eq_iSup` (module `FiniteOrbits`) then
writes `stableGeom Y` as the sum over all values `c` of the geometric
distributions at the class filter of `c` for the auxiliary tests
`stableTests Y.s D.Q`. On the other side `stableOver_eq` (module
`SemisimpleSupport`) identifies `D.over c` with the distributions supported at
`{c}`, and the singleton case of `supported_eq_sum` (module `Localization`)
identifies these with the summand at `c`. This is the private lemma
`split_stable` and the first conjunct.

## The geometric source as a sum of individual transfers

By the image hypothesis of `LeviTransfers`, `sourceGeom M` is the range of
`E.transfer`. The transfer of a tuple `d` is the finite sum
`∑ i, (E.levi i).transfer.dualMap (d i)` (lemma `apply_sum`). For each datum
`i`, the inverse image of `E.fibreSpan D` under the transpose of the `i`-th
test transfer contains every `(D i).over c`, hence all of
`stableGeom (E.levi i).Y` by the first step. So the range lies in
`E.fibreSpan D`. Conversely, an individual transfer of `δ ∈ (D i).over c` is
the transfer of the tuple `Pi.single i δ`, which `weightedFamilySum_single`
computes (lemma `single`). This is the lemma `span`.

## The test on individual transfers

Applying the same single-entry computation to the weighted sum, together with
`endoscopicIntegral_transfer` and the descent hypothesis `C.descends`, the
endoscopic integral of the individual transfer of `δ` equals the individual
weighted integral `(C.E.ambient i).individual (C.stable i) δ` (lemma
`individual`). By the third conjunct of `sourceStabilityLaws`,
`EndoscopicWeightedIdentity C` is the equality of the two integrals on
`sourceGeom M`, which by `span` is `E.fibreSpan D`. Equality there implies
`onFibres` at every individual transfer. Conversely, under `onFibres` the
kernel of the difference of the two integrals contains each transferred fibre,
hence their sum. This is the lemma `test`.

## The two conditional comparisons

Under `FibreDevelopments` each individual transfer from one fibre lies in the
span of `comparisonGenerators P C laws`: zero belongs to every span, and every
nonzero transfer belongs to the generating set. By `span`, `sourceGeom M` lies
in this span, and the second conjunct of `centralComparisonLaws`, applied with
the induction hypotheses, the expansions and the regular identity, gives
`EndoscopicWeightedIdentity C` (lemma `compare`).

For a system-dependent family `C : ComparisonInputsB t L` and `P : SystemDomain`,
each of the two clauses of `LocalInductionHypotheses (SystemDomain.assertion P)`
gives the corresponding clause for `ComparisonAssertion (SystemDomain.rows P)`:
a row in `SystemDomain.rows P` is `E.atSystem B` for a selected family `E`, and
the assertion for `E` contains the identity at `B` (lemmas `specialize_rows`
and `specialize`). `EndoscopicWeightedIdentityB C` asks for the measured
identity at every system `B`, which is `EndoscopicWeightedIdentity
(C.atSystem B)`; the previous implication applied to `C.atSystem B` with the
hypotheses at `B` gives it.
