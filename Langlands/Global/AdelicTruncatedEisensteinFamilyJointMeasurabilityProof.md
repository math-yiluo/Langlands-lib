# Joint measurability of truncated holomorphic Eisenstein families

`Langlands.Global.localTruncatedEisensteinFamilyJointMeasurability` proves
[`LocalTruncatedEisensteinFamilyJointMeasurabilityStatement`](AdelicTruncatedEisensteinFamilyJointMeasurabilityStatement.md).
For the supplied compact set \(C\) of imaginary spectral coordinates, it gives
almost-everywhere strong measurability in the spectral coordinate and the
norm-one rational coset for the product of Lebesgue measure restricted to \(C\)
and the quotient of the supplied norm-one Haar measure.

## Lean proof

The standard index \(J\) gives `J.roots ⊆ simpleRelativeRoots i ν` through
`Finset.mem_powerset` and `mem_simpleFinset`. From
`IsSquareIntegrableInducedForm`, the proof takes the inducing vectors' left
invariance under `parabolicQuotientSubgroup` and their continuity. It applies
`aestronglyMeasurable_normOneTruncation_standardEisensteinFamily` to these
inputs, the Iwasawa data for the minimal and the chosen standard parabolic,
the scalar continuation and the agreement in the regular chamber. The
lemma applies to every fixed truncation parameter \(T\), so the proof takes
the threshold \(c_0=0\).

In the fixed-parameter lemma, the Eisenstein sums in the regular chamber
give Borel group slices. `scalarMeromorphicSliceMeasurability` extends this
property to the common holomorphy domain, and
`standardEisensteinFamilyRationalInvariance` extends left rational invariance
by uniqueness of scalar meromorphic continuation.
[`AdelicStandardEisensteinTruncationMeasurability`](AdelicStandardEisensteinTruncationMeasurability.md)

Holomorphy gives continuity in the compact spectral variable, so the slice
measurability yields joint measurability on \(C\) times the norm-one group.
The truncation proof uses measurable integration on the compact unipotent
quotients, Borel cutoffs and countable sums over rational cosets. Left rational
invariance and a measurable section give joint measurability on \(C\) times
the norm-one quotient. A measurable extension from that product agrees
almost everywhere for \((\mathrm{volume}\!\restriction_C)\times\mu_Q\).
[`ArthurTruncationFamilyMeasurability`](ArthurTruncationFamilyMeasurability.md)

## Sources

- Arthur, *A trace formula for reductive groups I*, Lemma 5.1, printed p. 936
  (PDF p. 26), proves finiteness of the contributing rational cosets over
  \(\mathbb Q\). Source `arthur-1978-trace-formula-reductive-groups-I`, SHA-256
  `80ec482ea894e3af960e79cc1316ac2c2e806ad466f92c106650a59a0b2f17cc`.
- Arthur, *A trace formula for reductive groups II*, Lemma 1.4, printed
  pp. 95–96 (PDF pp. 10–11), uses truncation in an estimate for measurable
  families. Source `arthur-1980-trace-formula-reductive-groups-II`, SHA-256
  `12f250ae40730909b8cc1e9c0d679840fd0e57676f2772800f8688c125b6440f`.
- Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
  series*, §2, printed pp. 311–312 (PDF pp. 320–321), gives the regular
  Eisenstein series, the continuation setting and the truncation formula.
  Source `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, SHA-256
  `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
