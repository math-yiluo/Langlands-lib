# The rank-one property on compact-finite sections from its spherical case

This module proves `KPThetaSemilocalWhittakerRankOneKFiniteStatement` from three statements:

- `KPThetaFiniteComponentKFiniteStatement` (the span of the residues on compact-finite sections
  is isotypic at each finite place),
- `KPExceptionalResidueKFiniteStatement` (existence and properties of the exceptional residue on
  compact-finite sections), and
- `KPThetaSphericalWhittakerRankOneKFiniteStatement` (the rank-one property for vectors spherical
  away from `S`).

It does not prove these three statements; the result is conditional on them. The mathematics is
the reduction in the proof of Theorem II.2.5 of Kazhdan and Patterson (*Metaplectic forms*, Publ.
Math. IHÉS 59, 1984, §II.2, p. 126) from the spherical case to the general case, by adding the
finite places outside `S` one at a time with hypothesis (b) of that theorem. The argument is the
one of `Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneReduction`. Where
that module assumes `V_θ` stable under every right translation, this module uses the lemmas of
`Langlands.Covering.KazhdanPatterson.KPWhittakerRankOneLevelStable`, which assume stability only
under `D.liftedLevelAway ∅`. The inputs about `V_θ` are taken from the compact-finite statements.

## Declarations

- `infinite_kpNumberFieldAdelicProjection_of_mem_liftedLevelAway`: an element `k` of
  `D.liftedLevelAway X`, for any set `X` of places, has trivial archimedean projection,
  `AdelicGL.infinite K (r + 1) (kpNumberFieldAdelicProjection D k) = 1`. It is the lift of a
  family lying in the lifted levels, which are trivial at the archimedean places
  (`RestrictedProductCocycleData.infinite_kpNumberFieldAdelicProjection_coverMap`).
- `kpThetaSemilocalWhittakerRankOneKFiniteProperties_of_inputs`: for the number field cover built
  from the Hilbert symbol (`hcoeff`), `KPThetaFiniteComponentKFiniteProperties`,
  `KPExceptionalResidueKFiniteProperties` and `KPThetaSphericalWhittakerRankOneKFiniteProperties`
  imply `KPThetaSemilocalWhittakerRankOneKFiniteProperties`.
- `kpThetaSemilocalWhittakerRankOneKFinite_of_inputs`: the statements
  `KPThetaFiniteComponentKFiniteStatement`, `KPExceptionalResidueKFiniteStatement` and
  `KPThetaSphericalWhittakerRankOneKFiniteStatement` imply
  `KPThetaSemilocalWhittakerRankOneKFiniteStatement`. It instantiates the previous theorem; the
  first two statements are applied to rank `r + 1`.

## Proof of `kpThetaSemilocalWhittakerRankOneKFiniteProperties_of_inputs`

Write `𝓕` for `kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω` and
`W = span (θ '' 𝓕)`.

1. `KPExceptionalResidueKFiniteProperties` is stated for the set of sections `f` in
   `kpEisensteinSections` with `IsInfiniteSubgroupFinite (kpCoverProjection D)
   (kpArchimedeanCompact K (r + 1)) f`. This set has the same elements as `𝓕`
   (`mem_kpArchimedeanFiniteEisensteinSections`), so the chamber identity, the meromorphy and the
   residue limit of the target, which are stated on `𝓕`, give its hypotheses.
2. Its conclusion makes every `θ f` with `f ∈ 𝓕` a smooth metaplectic form: continuous,
   rationally invariant and of finite level. So `W` consists of continuous rationally invariant
   functions, and every element of `W` is right invariant under the lifted level away from a
   finite set of places (`exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel`, and
   `liftedLevelAway_anti` for sums).
3. `W` is stable under right translation by every `h ∈ D.liftedLevelAway ∅`, the hypothesis of
   the lemmas of `KPWhittakerRankOneLevelStable`. Such an `h` has
   trivial archimedean projection (`infinite_kpNumberFieldAdelicProjection_of_mem_liftedLevelAway`),
   so for `g ∈ 𝓕` the translate `R(h) g` lies in `𝓕`
   (`rightTranslation_mem_kpArchimedeanFiniteEisensteinSections`, module
   `KPExceptionalResidueKFiniteEquivariance`). The equivariance in
   `KPExceptionalResidueKFiniteProperties`, which requires that membership of the translated
   section, gives `R(h) (θ g) = θ (R(h) g) ∈ W`. No translation outside `D.liftedLevelAway ∅` is
   used, and the module does not assume that other translations preserve `𝓕`.
4. The realizations are irreducible and satisfy Schur's lemma
   (`KPFinitePlaceRealization.isIrreducible_rep`, `KPFinitePlaceRealization.exists_eq_smul_id`).
5. `KPThetaFiniteComponentKFiniteProperties`, whose chamber, meromorphy and residue hypotheses are
   stated on the same submodule `𝓕`, makes `W` isotypic at every finite set of places
   (`KPFinitePlaceRealization.le_iSup_factorIntertwiners`).
6. Hypothesis (b) gives Whittaker functionals of dimension `1` at the finite places `v` with
   `|n|_v = 1`, and every finite place has a realization
   (`nonempty_kpFinitePlaceRealization_of_irreducible`).
7. `KPThetaSphericalWhittakerRankOneKFiniteProperties` gives `KPWhittakerRankOneAway … ∅`
   (`kpWhittakerRankOneAway_empty_of_spherical`, whose argument is the conclusion of the spherical
   property for the space `W`). Then `kpWhittakerRankOneAway_finset_of_levelStable`,
   `exists_dual_forall_borelWhittakerCoefficient_eq_mul_of_levelStable` and
   `exists_dual_kpRealizationTensorSpace_of_tensor` give the conclusion.
