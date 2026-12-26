# The cell decomposition of the inner face terms, from the cell data

The theorem `faceCells_of_reductions` derives `FaceCellsOuterStatement` (module `FacetFaceCellsOuter`) from
statements of the Library. It is steps (3)–(9) of the proof of Lemme 5.1 of Waldspurger,
*Endoscopie et changement de caractéristique : intégrales orbitales pondérées* (2009), §5.3,
pp. 1787–1791. The proof uses the following hypotheses.

- `DoubleCosetsStatement` (module `FacetDoubleCosets`) and `TranslatedLawStatement` (module
  `FacetTranslatedLaw`);
- `LeviFixesStatement` (module `FacetLeviFixes`) and `FaceLeviStatement` (module
  `FacetFaceLevi`), each over both fields;
- `CommonReductionStatement` (module `FacetModelPieces`), `RadicalMeasureStatement` (module
  `FacetRadicalTest`), `LeviMassStatement` (module `FacetLeviMass`) and `HeightLawStatement`
  (module `FacetHeightLaw`);
- `NestedParabolicStatement` (module `LeadingFaceProjection`), over both fields;
- for the slices in the Levi, `LeviParabolicsStatement`, `LeviBaseStatement`,
  `SubsystemTransportStatement` and `SubsystemLatticeStatement`, each over both fields.

`RadicalIntegralStatement` is the Library theorem `radicalIntegral`, and the finiteness of the
grades is `finiteGrade`. The specialization `faceCells_of` takes `CommonModelStatement`
in place of `CommonReductionStatement` and applies `CommonModelStatement.reductions`
from `FacetPairedReduction` to obtain the two full reductions.

## Proof

Fix the data of the statement and an inner face `j`. Let `s` be the transport of the Levi of
the slices. It is invariant and has the positions `v₀` and `v`, by restriction from `t`.

1. **A compact of the Levi.** `exists_paired_at_of_reductions` (module `FacetPairedReduction`,
   from `CommonReductionStatement`) gives a residual `Z₁` of `s` at `v` and compacts `U₁`, `U₁'` of the
   two Levi data at `Z₁`. By `LeviFixesStatement` at `v`, the inclusion `J.l` of the Levi maps
   the compact of `U₁` into that of `U`. This gives `j₁ = L.inclusion U U₁`, and likewise
   `j₁'`.
2. **The parabolic of the Levi.** Part 2 of `FaceLeviStatement`, for the parabolic `Q j` of the
   face, gives a parabolic `J₂` of the Levi with roots `(a j).roots ∩ T`. On the Levi its face
   weight and its height are those of `Q j`, and its rational points shift the height of `Q j`
   additively. The same holds over `F'` with `J₂'`.
3. **The cells.** `DoubleCosetsStatement`, for `J₂`, `J₂'`, `U₁`, `U₁'` and the inclusions
   `j₁.trans i`, `j₁'.trans i'`, gives common cell motions `a' c` and representatives `r c`,
   `r' c` whose cells partition the two groups. The positions `v' c` are the targets of the
   motions. The residuals `Z₂ c` and `Z₀₂ c` are those of the motions. The compacts `U₂ c`,
   `U₀₂ c` and the inclusions `i₂ c` are the moved compacts, the outer moved compacts and the
   inclusions of the representatives.
4. **Slices and radical measures.** `exists_paired_slices` (module `FacetLeviSlice`) gives at
   each target a common transport `s₂ c` with slices of `J₂` and `J₂'`.
   `RadicalMeasureStatement` gives a common weight `w c` and exponent `cc c` with radical
   measures of `J₂` and `J₂'` at the moved compacts. The weight vanishes on the Levi roots of
   the face.
5. **The common tests.** `Φ c` is the translated kernel test of `Q j` over `F` at the
   representative `J.l n_c`. Over `F'` the translated kernel test at `J'.l n'_c` is the same
   function (`translatedKernelTest_eq`, module `FacetTranslatedMean`). Its translated masses
   agree by `TranslatedLawStatement`. The integral points come from `LeviFixesStatement` at
   `v₀`, the graded motions from the outer motions of the representatives, and the coordinate
   restrictions from `SubsystemLatticeStatement`. The test `ψ₂ c` is built from `Φ c` as in
   `innerTerm_eq_sum_slices` (module `FacetLowerSum`). Over `F'` it is the same function,
   since the two lifts of heights and the two inclusions of the Levi roots differ only in
   proofs.
6. **The common coefficients.** `κ c = mes(K'_c) / J₂.leviMass U₁ n_c`. By `leviMass_moves` the
   Levi mass is that of the moved compact at `1`. This agrees over the two fields by
   `LeviMassStatement`, and the volumes of the moved compacts agree by the first part of
   `HeightLawStatement`.
7. **Each field.** `exists_sum_slices` (module `FacetLowerSum`) gives the required identity on
   every regular orbit. Its hypotheses come from the steps above:
   - the face weights and heights from step 2;
   - the additivity of heights, in the form `hq`, from the shift property of step 2;
   - the projection of heights from `NestedParabolicStatement` for `Q j ⊆ J`;
   - the coordinate restriction along `j₁.trans i` from `SubsystemLatticeStatement`;
   - `T ⊆ R` from `J.sub`.
