# Proof of the tests for the local theorems

The theorem `mainTermsLaws` proves `MainTermsLaws` (module
`MainTermsStatement`). Each part first replaces a measured assertion by its
coordinate version, using `sourceStabilityLaws` from the module
`SourceStabilityProof`: for a submodule \(D\) of `Dist M.tests` and a map
\(I\), `MeasuredAgreement M X D I J` holds exactly when \(I\gamma = J\gamma\)
for every \(\gamma \in D\), and `MeasuredStability M X R D I` holds exactly
when \(I\delta\) lies in `stableDual X.tests (sourceRows X R)` for every
\(\delta \in D\).

## Stability: MW II.1.10

`StableInputs.integral` is the stable subtraction `stableWeighted` of the
invariant row and of extensions to all of `Dist M.tests` of the lower rows,
which are given only on the stable geometric source
`stableSourceGeom M S.levi`.

* `subtract_eval` evaluates this subtraction at a vector \(\delta\) of the
  submodule and a test \(f\). Each chosen extension agrees with its lower row
  on the submodule. Evaluation commutes with the finite sum, and the dual
  transfer evaluates a row at the transferred test. Since every datum of the
  family is elliptic, `endoscopicFactor` is the reciprocal of
  `matrixCenterIndex`. The value is therefore
  \[
    I(\delta)(f) - \sum_i \mathrm{index}_i^{-1}\, S_i(\delta)(t_i f),
  \]
  where \(I\) is the invariant row, \(S_i\) the \(i\)-th lower row, \(t_i\)
  the transfer of tests of the \(i\)-th datum and \(\mathrm{index}_i\) its
  `matrixCenterIndex`.
* `annihilator_test` restates membership in `stableDual` as vanishing on
  `stableKernel`, the definition of the dual annihilator.
* `kernel_test` combines the two: the subtraction at \(\delta\) lies in the
  stable dual exactly when, for every \(f\) in the stable kernel, the
  invariant integral at \((\delta, f)\) equals the sum above.

For each system \(B\) the first part of `mainTermsLaws` rewrites
`MeasuredStability` by `sourceStabilityLaws` and applies `kernel_test` to each
element of the stable geometric source.

## Comparison: MW II.1.16 and III.7.4(1)

* `transfer_test` works with a submodule \(D\) contained in `sourceGeom M`,
  for a family `E : LeviTransfers L`, rows \(S\) satisfying `E.Descends S`,
  and a map \(I\). The descent hypothesis and `endoscopicIntegral_transfer`
  (module `WeightedQuotientProof`) give `E.integral S (E.transfer d) =
  E.weighted S d` for every tuple \(d\). Agreement on \(D\) therefore implies
  the tuple identity for every \(d\) whose transfer lies in \(D\). For the
  converse, `E.image` states that the range of `E.transfer` is `sourceGeom M`.
  It lifts each element of \(D\) to a tuple, and the identity of that tuple
  gives agreement at the element.
* `geometric_test` takes \(D\) to be `sourceGeom M`. The membership condition
  then holds for every tuple, again by `E.image`.

The second part of `mainTermsLaws` applies `geometric_test` to the stable rows
for the full comparison. For the regular comparison it applies `transfer_test`
with \(D\) the regular geometric source `regularGeom L`, whose inclusion in
`sourceGeom M` is the first clause of `sourceStabilityLaws`. The full
comparison implies the regular one: the tuple identity for all tuples gives it
for those with regular transfer. The third part applies `geometric_test`
separately to the rows `C.variant B` of each system \(B\).
