# Continuity of the Levi-model change on the orbit-section spaces

A semistandard index `p` has an intrinsic Levi subgroup of rational points, and the
Library describes it through algebraic Levi models `m : LeviModel p`. The space
`C^∞(O,P)` of smooth sections over an orbit of unitary unramified twists (Waldspurger
(2003), registered as `waldspurger-2003-plancherel`, VI.3, printed p. 301) is
attached to the Levi subgroup and its compact picture, not to the model; the Library's
section topology is nevertheless defined through the torus coordinates
`m.unitaryCoordinates` of a model. The module proves that the published model change
`SourceModelComparison.smoothModelChange` is continuous for these topologies. The
statement and its proof are derived content: the source never chooses a model.

## Spaces

For a model `m`, a compact picture `d : CompactData p` and an irreducible admissible
representation `pi` of the Levi subgroup,

- `ModelSectionLevel m d pi H` is the published `OrbitSectionLevel` at the compact open
  subgroup `H`: the smooth sections fixed by `H × H`, with the seminorms
  `sup_z |∂_l (ℓ ∘ R q)(z)|` over lists `l` of torus directions and linear forms `ℓ` on the
  compact picture (`OrbitSectionTopology`);
- `ModelSectionSpace m d pi` is the published `OrbitSectionSpace`, carrying the
  inductive-limit topology of these levels;
- `ModelSectionSpace.toSections` is its identification with `smoothOrbitSections m d pi`.

These are abbreviations of the published constructions at the model's norm characters,
unitary coordinates and the compact picture's data.

## Coordinate change

`exists_unitaryCoordinatePoint`, `unitaryCoordinateChange`,
`unitaryCoordinateChange_eq_monomial`, `compactOrbitValue` and
`compactOrbitValue_modelChange` restate as public declarations the coordinate-change
lemmas that `RationalSemistandardModelSmoothComparisonProof` proves privately, with the
same proofs. Each coordinate of a model is evaluation at a point of the literal Levi
subgroup (a lift of a vector of `rationalReductiveValuationBasis` by
`rationalValuationImageProjection_surjective`, carried by `LeviModel.pointHomeomorph`).
Evaluation at such a point is a Laurent monomial in the coordinates of `n`
(`LeviModel.unitaryCoordinates_hasLaurent`), so the change of coordinates
`unitaryCoordinateChange m n`, from the torus of `n` to the torus of `m`, is
`finiteTorusMonomial a` for an integer matrix `a`.
`compactRestriction_smoothModelChange` then says that, in torus coordinates, the compact
restriction of `smoothModelChange m n d hsm pi v` at `z` is the compact restriction of
`v` at `unitaryCoordinateChange m n z`: the model change keeps the actual characters and
inducing objects (`compactOrbitValue_modelChange` holds by `rfl`).

## Continuity

`levelChange m n d pi hsm H` is the model change on the level `H`; the image is again
`H × H`-invariant, because the action on sections only involves the twisted inducing
objects, which `LeviModel.orbitSectionsModelEquiv` keeps.
`continuous_levelChange` proves it continuous through
`WithSeminorms.continuous_of_isBounded` and `Seminorm.IsBounded.of_real`. For the
seminorm of `n` indexed by `(l, ℓ)`, the function `ℓ ∘ R` of the image is the function
`f = ℓ ∘ R` of the section for `m` composed with `finiteTorusMonomial a`. By
`norm_torusPartialDerivList_comp_monomial_le` (`TorusMonomialMixedDerivativeBound`), its
`l`-th mixed derivative is bounded by `∏_{k ∈ l} Σ_j |a_{jk}|` times a bound for all
derivatives of `f` of order at most the length of `l`. Such a bound is the finite
supremum of the seminorms of `m` indexed by `(l', ℓ)` for the lists `l'` in
`torusDerivativeLists`, by `norm_torusPartialDerivList_le_orbitSectionSeminorm`; the
seminorm of the image is then bounded by `orbitSectionSeminorm_le_iff`.

`sectionChange` is the model change as a linear map of the section spaces, and
`sectionChangeCLM m n d pi hsm` is the continuous linear map obtained from the
criterion `OrbitSectionSpace.mkCLM`: on every level, `sectionChange` composed with
`OrbitSectionSpace.ofLevel` equals `ofLevel` composed with `levelChange`, which is
continuous by `continuous_levelChange` and `OrbitSectionSpace.continuous_ofLevel`.
`toSections_sectionChangeCLM` records, by `rfl`, that its underlying sections are those
of `smoothModelChange`.
