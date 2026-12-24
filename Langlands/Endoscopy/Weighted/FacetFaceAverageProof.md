# Reduction of `FaceAverageStatement` to the face and cell statements

The module proves two conditional forms of `FaceAverageStatement` (J.-L. Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées*, §5.3, Lemme 5.1, pp. 1786–1791). Neither is an unconditional proof: each takes other
Library statements as hypotheses.

`Langlands.Endoscopy.Weighted.Facet.faceAverage_of_cells` derives `FaceAverageStatement`
from

- `HeightLawStatement` (module `FacetHeightLaw`), for the equality of the mean
  tests of the two fields;
- `FaceSplittingStatement` (module `FacetWeightSplit`), the splitting of the face
  weight of `J` into the weight of the top face and the inner faces
  (Waldspurger, §4.7(3)–(5));
- `FaceLeviStatement` (module `FacetFaceLevi`), in each of the two fields: the
  face weight of `J` on the Levi of the slice is Arthur's weight of the slice's
  parabolics, and rational Levis of parabolics of that Levi lift to the ambient
  group;
- `FaceCellsOuterStatement` (module `FacetFaceCellsOuter`): the cell decomposition of the
  inner face terms (Waldspurger, §5.3(3)–(9)), recalled below.

## The cell statement

`FaceCellsOuterStatement` (module `FacetFaceCellsOuter`) takes the hypotheses of `FaceAverageStatement`, slices `L`,
`L'` of `J`, `J'`, and splitting families `Q`, `Q'` of the face weights
(`J.Splits Q`, `J'.Splits Q'`). For each inner face `j` it gives a number of
cells `m`, and per cell `c` parabolic roots `q₂ c`, a position `v' c`, a transport
`s₂ c` on the Levi roots of the face, residual groups `Z₂ c` of `s` and `Z₀₂ c`
of `t₀`, a test `ψ₂ c` and a coefficient `κ c`, all common to both fields, with
the positions and finiteness of the grades for `s` and `t₀`, and admissibility
inherited from `t`. In each field it gives parabolics `J₂ c` of the ambient
datum `L.inherited` of the slice, with Levi roots those of the face, slices
`L₂ c` of them, compacts `U₂ c` at `Z₂ c`, compacts `U₀₂ c` of the outer datum
at `Z₀₂ c` and inclusions `i₂ c`, such that on every regular orbit the inner
term `L.innerTerm … Q U i ψ j` of module `FacetFaceTop` equals
`∑ c, κ c * (L₂ c).integral … (U₂ c) (i₂ c) (ψ₂ c)`.

## The proof

The predicate `FaceAverageFor … T` is `FaceAverageStatement` with the Levi roots
`T` and the data other than the transports, positions and parabolic roots fixed.
`faceAverageFor` proves it by well-founded induction on `T` among the subsets of
the finite index set `D.I`.

1. **Mean tests.** `Inherited.Parabolic.meanTest_eq_of_heightLaw`: the
   outer-mass clause of `HeightLawStatement` gives
   `J.outerMass U i d H σ = J'.outerMass U' i' d H σ`, and
   `Inherited.Parabolic.mean_eq` (module `FacetMean`) gives
   `J.meanTest U i ψ = J'.meanTest U' i' ψ`.
2. **Top term.** For a regular `z`, the orbit of `J.point z` under the Levi is
   closed (`Inherited.Parabolic.closed_orbit_of_regularIn`: `z` is toral for a
   rechart, hence semisimple). With the first part of `FaceLeviStatement` and
   the splitting family `Q`, `Slice.integral_eq_value_add` (module
   `FacetFaceTop`) writes `L.integral` as `L.value` at the mean test plus the
   sum over `j` of the inner terms.
3. **Cells.** `FaceCellsOuterStatement` writes each inner term as a combination of
   normalized integrals of slices `L₂ c` in the ambient datum `L.inherited`. The
   Levi roots `(a j).levi` of each face are a proper subset of `T`, so the
   induction hypothesis applies to `L₂ c` and its counterpart `L₂' c` over `F'`,
   with the ambient datum `L.inherited`, the outer data `Y₀`, `Y₀'` and the
   inclusions `i₂ c`, `i₂' c`. It gives the equality of their mean
   tests and common corrections `bb j c` with which both descend.
4. **Assembly.** `Slice.cellCorrections` lists, for one cell, the correction
   `Slice.correction` of `L₂ c` at its mean test with coefficient `κ c`,
   followed by the corrections `bb j c` scaled by `κ c`, all lifted from the
   transport `s` to `t` (`Correction.lift`, `Correction.smul`). Lower data of
   `L.inherited` become lower data of the ambient datum through the Levi of `J`
   (`Slice.liftLower`, using the third part of `FaceLeviStatement`).
   `Slice.cell_combines` and `Slice.innerTerm_expresses` show that each inner
   term is expressed (`Inherited.Parabolic.Expresses`) by the concatenated cell
   corrections, and `Expresses.sum` adds the faces. Over `F'` the same
   corrections arise, because the mean tests of `L₂ c` and `L₂' c` agree by
   step 3 and the remaining data are common. With step 2 this is
   `L.Descends U i ψ a` and `L'.Descends U' i' ψ a`
   (`Slice.descends_iff`).
5. **Roots and admissibility.** By `forall_concat`, the conditions are checked
   cell by cell: the top correction of a cell has roots `(a j).levi ⊂ T` and
   admissible transport by `Transport.Restricts.admissible`; the lifted lower
   corrections have roots inside `(a j).levi` and are admissible, by the
   induction hypothesis.

`faceAverage_of_cells` instantiates `faceAverageFor`.

## Composition with the cell decomposition

`faceAverage_of_inputs` derives `FaceAverageStatement` from the input statements
of `faceAverage_of_cells` and of `faceCells_of` (module `FacetFaceCellsOuterProof`),
which proves `FaceCellsOuterStatement`. Its hypotheses are:

- `HeightLawStatement` (module `FacetHeightLaw`), used by both reductions;
- `FaceSplittingStatement` (module `FacetWeightSplit`);
- `FaceLeviStatement` (module `FacetFaceLevi`) over `F` and over `F'`, used by both
  reductions;
- `DoubleCosetsStatement` (module `FacetDoubleCosets`), `TranslatedLawStatement`
  (module `FacetTranslatedLaw`), `CommonModelStatement` (module `FacetModel`),
  `RadicalMeasureStatement` (module `FacetRadicalTest`) and `LeviMassStatement`
  (module `FacetLeviMass`);
- over `F` and over `F'`: `LeviFixesStatement` (module `FacetLeviFixes`),
  `NestedParabolicStatement` (module `LeadingFaceProjection`),
  `LeviParabolicsStatement` (module `FacetLeviSlice`), `LeviBaseStatement`
  (module `FacetLeviBase`), and `SubsystemTransportStatement` and
  `SubsystemLatticeStatement` (module `FacetSubsystem`).

The proof applies `faceAverage_of_cells` to `HeightLawStatement`,
`FaceSplittingStatement`, the two instances of `FaceLeviStatement` and the
instance of `FaceCellsOuterStatement` given by `faceCells_of`.

## Definitions

The module introduces the following auxiliary definitions for the induction. None of
them is a notion of the source. Each one names a step of the proof of Lemme 5.1.

- `Inherited.Parabolic.Expresses J G a`: there are lower data `E j` of the
  corrections `a j`, chosen before the orbit, such that on every regular orbit `z`
  and for every orbit measure the function `G` equals
  `∑ j, (a j).coefficient * (E j).value …`. This is the form of the conclusion of
  Lemme 5.1(ii): a function of the orbit is a combination, with field-independent
  coefficients, of the weighted orbital integrals of proper Levis. `Slice.descends_iff`
  shows that `L.Descends U i ψ a` is `Expresses` for the difference
  `L.integral … - L.value … (J.meanTest U i ψ)`.
- `Inherited.Combines Y H a`: the same with an extra datum `X z` on each orbit
  instead of the measure and the centralizer condition.
- `Inherited.Parabolic.concat a`: the corrections of finitely many families, listed
  one after the other (indexed through `finSigmaFinEquiv`).
- `Correction.lift hs c`: a correction for the transport `s` of a Levi, viewed as a
  correction for the ambient transport `t` (same roots, transport, position, depth,
  test and coefficient; the restriction composes by `Transport.Restricts.trans`
  from `FacetGradeRestriction`).
- `Correction.smul κ c`, `Inherited.Lower.smul κ E`: the correction with coefficient
  multiplied by `κ`, and the same lower datum for it.
- `Inherited.Parabolic.Slice.LeviLifts J`: every rational Levi of a rational
  parabolic of the Levi of `J` is a rational Levi of a rational parabolic of the
  ambient group, compatibly with the inclusion (the third part of
  `FaceLeviStatement`).
- `Inherited.Parabolic.Slice.liftLower hl E`: a lower datum of the ambient datum
  `L.inherited` of a slice, as a lower datum of `Y` for the lifted correction.
  `liftLower_value` shows that its value is unchanged.
- `Inherited.Parabolic.Slice.cellCorrections`: the corrections of one cell, as in
  step 4 above.

## Auxiliary results

- `Transport.Restricts.trans`, `Chart.Coordinates.Restricts.trans`: restriction
  composes.
- `Correction.lift`, `Correction.smul`, `Inherited.Lower.smul`: corrections and
  lower data transported to the ambient transport or rescaled.
- `Chart.RegularIn.mono`: regularity for a larger root set implies regularity
  for a smaller one.
- `Inherited.Parabolic.concat`, `forall_concat`, `Expresses.congr`,
  `Expresses.zero`, `Expresses.sum`, `Expresses.of_sum`: concatenation of
  correction families and the corresponding sums of expressed functions.
