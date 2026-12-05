# Detecting cohomology sheaves at a separably closed point

The module `Langlands.Correspondence.Laumon.PointStalkDetection` shows that on a separably
closed point `Spec F` a cohomology sheaf of a bounded constructible `ℚ̄_ℓ`-complex vanishes as soon
as the corresponding cohomology module of its stalk coefficient complex vanishes. It is a
supporting module of `LocalFourierConcentrationReductionProof`: there it turns the degree
conditions on the stalk cohomology of the global vanishing cycles into the vanishing of
cohomology sheaves at the closed pair.

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`.

- `isZero_homology_of_isZero_pointSectionsCohomology ℓ hF hsep hD n h`: for a field `F`
  (given as `hF : IsField F`) that is separably closed, and a bounded constructible complex `D` of
  `ℚ̄_ℓ`-modules on `Spec F`, if `pointSectionsCohomology D n` is zero then the `n`-th cohomology
  sheaf of `D` is zero.
- `isZero_homology_leftDerivedUpperStar_of_isZero_pointStalkCohomology ℓ hF hsep f C x hD n h`:
  the same for the stalk `Lx^* C` of a complex `C` on the strict special fibre of a chart `f` at a
  point `x : Spec F ⟶ strictChartSpecial ι₀ f`, with the hypothesis on `pointStalkCohomology`.

## Proofs

By `isFree_homology_of_boundedConstructible` (module
`Langlands.Correspondence.Laumon.GeometricPointCoefficientSections`) the `n`-th cohomology sheaf
of `D` is isomorphic to a finite biproduct of `r` copies of the unit. The isomorphism
`pointSectionsCohomologyIso` identifies `pointSectionsCohomology D n` with the sections of that
sheaf, and `biproductRegularCoefficientSectionsLinearEquiv` identifies the sections of the
biproduct with `Fin r → Γ ℚ̄_ℓ`. The ring `Γ ℚ̄_ℓ` is nontrivial
(`nontrivial_Γ_padicAlgClRingObj`), so if the module is zero then `r = 0`, and the cohomology
sheaf is the empty biproduct, which is zero.

The second statement is the first for `D = Lx^* C`, since `pointStalkCohomology` is by definition
the cohomology of the stalk coefficient complex of `Lx^* C`.
