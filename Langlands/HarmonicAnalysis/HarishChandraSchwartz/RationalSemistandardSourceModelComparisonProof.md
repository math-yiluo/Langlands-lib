# Model independence of the semistandard source character Haar, packets and forms

This module proves
`Langlands.HarishChandraSchwartz.RationalSemistandard.SourceModelComparison.ModelSourceComparisonStatement`
of `RationalSemistandardSourceModelComparison`. The theorem is
`Langlands.HarishChandraSchwartz.RationalSemistandard.SourceModelComparison.modelSourceComparison`.
All declarations below are in the namespace
`Langlands.HarishChandraSchwartz.RationalSemistandard.SourceModelComparison`.

Two `LeviModel`s `m` and `n` present the same literal Levi subgroup. They have
algebraic split components `a` and `b` whose split centers agree
(`hc : m.splitCenter a = n.splitCenter b`). The theorem says two things.

1. The source character Haar measure of `m, a` (the I.1 normalization of
   Waldspurger (2003), `SourceMeasure.unitaryCharacterHaar`) is carried by
   `unitaryModelHomeomorph m n` to that of `n, b`.
2. After the smooth section reindexing `smoothModelChange`, the actual packet
   functions `OrbitPacketData.packetLinear` and the weighted orbit forms
   `SourceForm.weightedOrbitForm` of the two models agree. The second model uses
   the prescribed quotient Haar `quotientModelHaar m n a b hc mu` and the
   square-integrability witness `squareIntegrable_modelHaar`.

The field and representation-carrier universes `u` and `uV` stay independent,
and the theorem is proved at every parameter of the statement. In the second
conjunct, the proof introduces the maximal-split-torus, generic-cocharacter and
special-compact hypotheses (and the equalities of the compacts); the rest of
the argument does not use them.

## Route of the Lean proof

### The character Haar measure (section `Haar`)

`SourceMeasure.unitaryCharacterHaar k s hs hindex` is the pushforward through
`SourceMeasure.unitaryCharacterHomeomorph k` of
`rationalUnitaryUnramifiedCharacterHaar s _ hindex`. By
`rationalUnitaryUnramifiedCharacterHaar_eq_smul_probability`, this measure is the
cardinality of the kernel of `rationalUnitaryUnramifiedCharacterRestrict s`
times the probability Haar measure `rationalUnitaryUnramifiedProbabilityHaar`.

- `mem_restrictKer_iff`: a character lies in that kernel exactly when, read on
  the literal Levi through `k.pointHomeomorph`, it is trivial on
  `k.splitCenter s`. The proof uses `mem_rationalUnitaryUnramifiedCharacterRestrict_ker`.
- `intrinsicModelEquiv` composes `SourceMeasure.unitaryCharacterHomeomorph m`,
  `unitaryModelHomeomorph m n` and the inverse of
  `SourceMeasure.unitaryCharacterHomeomorph n`. By `intrinsicModelEquiv_apply`
  (proved by `rfl`), it does not change values on literal Levi points.
- `restrictKer_card`: because the split centers agree (`hc`), this equivalence
  restricts to a bijection of the two kernels, so they have the same `Nat.card`.
- `unitaryCharacterHaar_model` (part 1): pull the scalars out with
  `Measure.map_smul` and use `restrictKer_card`. Both sides are then pushforwards
  of probability Haar measures through continuous multiplicative equivalences,
  hence Haar probability measures on the compact group of unitary characters of
  `n`. Compactness comes from `n.unitaryCoordinates`. Mathlib's
  `Measure.isHaarMeasure_eq_of_isProbabilityMeasure` makes them equal.

### Degree-normalized product forms (section `FormCongr`)

`formalDegreeProductForm_congr`: two `CompactInduction.formalDegreeProductForm`s
of one smooth representation, built from two central subgroups and quotient Haar
measures, are equal once their formal degrees are equal. Both are rescalings of
the same `productForm` by the inverse formal degree
(`formalDegreeProductForm_eq`), for one invariant positive form obtained from
`isUnitarizable_of_isSquareIntegrableModCentralSubgroup`.

### Classes, orbits and orbit measures (section `Orbit`)

Here `CM`, `CN` are the two split centers, `muN = quotientModelHaar m n a b hc mu`
and `UMH = unitaryModelHomeomorph m n`.

- `splitCenter_map_refl`: the identity of the literal Levi carries `CM` onto `CN`.
- `isSquareIntegrable_model_iff`: square integrability modulo `CM` for `mu` is
  equivalent to square integrability modulo `CN` for `muN`, for every
  representation of the literal Levi. This is
  `isSquareIntegrableModCentralSubgroup_comp_iff` for the identity, with the
  defining equality of `muN`.
- `formalDegree_model`: the formal degrees for `mu` and `muN` agree. This is
  `representationFormalDegree_pullback` (module `FormalDegreePullbackProof`) for
  the identity, after identifying `ρ.comp id` with `ρ`.
- `isDiscreteSeriesClass_model_iff`, `classModel` and `classModelInv`: a smooth
  dual class is a discrete-series class for `CM, mu` exactly when it is one for
  `CN, muN`. So the same class is read in either model.
- `orbitModel` and `orbitModelInv` map the twist orbit of the base class of `pi`
  for `m` to that for `n`, and back. They are the identity on classes, and the
  twisting character `z` is replaced by `UMH z`, which has the same values.
  `orbitModel_orbitMap` (`rfl`) says that `orbitModel` sends
  `discreteSeriesOrbitMap … z` to `discreteSeriesOrbitMap … (UMH z)`.
  `orbitModel_representative` (`rfl`) matches the classes of unitary orbit
  representatives under `m.representativeModelEquiv n pi`.
- `orbitModelHomeomorph`: these maps form a homeomorphism. Continuity is
  checked through the quotient maps `isOpenQuotientMap_discreteSeriesOrbitMap`,
  using `orbitModel_orbitMap` and the continuity of `UMH`.
- `stabilizer_card_model`: `UMH` restricts to a bijection of the two self-twist
  stabilizers `discreteSeriesStabilizer`.
- `map_normalizedOrbitMeasure_model`: `orbitModelHomeomorph` carries
  `SourceMeasure.normalizedOrbitMeasure m a ha hindexA mu …` to
  `SourceMeasure.normalizedOrbitMeasure n b hb hindexB muN …`. Both are written
  with `SourceMeasure.normalizedOrbitMeasure_eq_smul_map` as the reciprocal
  stabilizer cardinality times the pushforward of the character Haar measure
  through the orbit map; the stabilizers are finite by
  `SourceMeasure.finite_literalDiscreteSeriesStabilizer`. The cardinalities
  agree by `stabilizer_card_model`, and the pushforwards agree by
  `orbitModel_orbitMap` and part 1.
- `integral_orbitModel`: an integral over the second orbit equals the integral
  of the composite with `orbitModel` over the first orbit. This is
  `integral_map_equiv` for the homeomorphism.

### Pointwise comparison of the integrands

- `orbitDensity_model`: `SourceForm.orbitDensity` (the orbit Plancherel weight)
  takes the same value at `x` and `orbitModel x`. Write `x` as an orbit-map image
  (the orbit map is surjective). `SourceDensity.orbitPlancherelWeight_orbitMap`
  reduces both sides to the Plancherel weight at
  `SourceDensity.characterRestrict`, and the two restricted characters agree
  pointwise by `SourceDensity.characterRestrict_apply`.
- `coefficient_orbitModel`: the normalized coefficients `SourcePacket.coefficientMap`
  agree. Every orbit point is the class of a unitary representative
  (`unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective`), and there this is
  `coefficient_model` of `RationalSemistandardSourceModelComparison`.
- `representativeForm_model`: the degree-normalized product forms
  `SourceForm.representativeForm` of corresponding representatives agree. This
  follows from `formalDegreeProductForm_congr` and `formalDegree_model`.
- `pairing_orbitModel`: the orbit pairings `SourceForm.pairing` agree. This follows from
  `SourceForm.pairing_representative` and `representativeForm_model`.

### The theorem

`modelSourceComparison` proves part 1 by `unitaryCharacterHaar_model`. For part 2,
the packet function is an integral over the orbit, at each point `g`, of the
orbit density times the coefficient. The weighted orbit form is an integral of
the orbit density times the pairing. In both cases `integral_orbitModel`
rewrites the second model's integral over the first orbit. The integrands then
agree pointwise by `orbitDensity_model`, `coefficient_orbitModel` and
`pairing_orbitModel`.
