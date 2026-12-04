# Exactness of the local Fourier transforms from their concentration in degree one

Module `Langlands.Correspondence.Laumon.LocalFourierExactReduction`, namespace
`Langlands.Henniart.Laumon`. Everything in the module is proved.

## Result

- `localFourierExactReduction : LocalFourierExactReductionStatement.{u}`, that is,
  `LocalFourierConcentrationStatement.{u} → LocalFourierExactStatement.{u}`. The statement is
  described in `LocalFourierExactReductionStatement.md`. Both propositions are in
  `Langlands.Correspondence.Laumon.LocalFourierComparison`.

The theorem formalizes Laumon (1987), (2.5.1), printed p. 165: "Les assertions (i) a), (ii) a)
et (iii) a) de (2.4.3) résultent immédiatement de (2.4.2.2)". The exactness of the three local
Fourier transforms follows from the concentration of the vanishing cycles of their kernels in
degree one.

## The system of maps

The conclusion asks for one `LocalFourierSystem k`, chosen before the phase and the inputs. The
module constructs it from the functorial cones of specialization. The maps on vanishing cycles
must send distinguished triangles to distinguished triangles. Third components of morphisms of
triangles are not unique, so an arbitrary system need not have this property.

- `chartConeSystemOfCoefficients f`, for a strict chart `f : X ⟶ Spec A` with
  `ι : A →+* endStrictRing k`, is the cone system `chartConeSystem`. Its cones are
  `chartSpecializationCone` (module `ChartSpecializationCone`), its action is the third component
  of the action triangles (module `ChartConeActionLaws`), and its coefficient comparisons are
  `chartConeCoefficient` (module `ChartConeCoefficients`). The weak étaleness hypothesis of the
  cones is discharged by `strictTraitGenericPointsWeaklyEtale` (module
  `StrictTraitGenericWeaklyEtaleProof`).
- `exists_chartVanishingTriangle_hom_comparison` specializes
  `exists_chartVanishingTriangle_hom_algebraic` (module `VanishingCyclesGenericFibreTriangle`) with
  the specialization square of `nearbyGenericFibreComparison_spec` (module
  `NearbyGenericFibreProof`). It gives a morphism from the vanishing-cycles triangle of the
  separable closure to that of the algebraic closure, over the identity and the nearby-cycles
  comparison.
- `chartConeMaps f : VanishingCyclesMaps ι f` takes its maps `Φ(g)`, its action and its
  coefficient comparisons from `chartConeSystemOfCoefficients f` through
  `VanishingCyclesConeSystem.toMaps` (module `VanishingCyclesMapsReduction`). Its generic-fibre
  comparisons are the third components of the morphisms chosen in
  `exists_chartVanishingTriangle_hom_comparison`.
- `chartConeMaps_isSystem`: these maps form a compatible system. Functoriality, equivariance
  and coefficient compatibility come from `toMaps_isFunctorial`, `toMaps_isEquivariant` with
  `chartConeSystem_isEquivariant`, and `toMaps_isCoefficientCompatible` with
  `chartConeSystem_isCoefficientCompatible` (module `ChartConeCoefficientLaws`). Generic
  compatibility comes from `VanishingCyclesMaps.isGenericCompatible_of` (module
  `VanishingCyclesTriangleReduction`).
- `localFourierConeSystem k : LocalFourierSystem k` is `chartConeMaps` on the chart
  `localFourierChart k : T ×_k T' ⟶ T'`.

## Distinguished triangles

- `exists_distinguished_chartConeMaps`: if `g₁ : K₁ ⟶ K₂` and `g₂ : K₂ ⟶ K₃` are the first two
  morphisms of a distinguished triangle on a strict chart, then so are the maps `Φ(g₁)` and
  `Φ(g₂)` of `chartConeMaps f`. By `toMaps_map`, `Φ(g)` is the map `FunctorialCone.transportMap`,
  which conjugates the cone functor `H` of `chartSpecializationCone` by the isomorphisms
  `FunctorialCone.thirdIso` between the chosen vanishing cycles and `H`. So `(Φ(g₁), Φ(g₂))` is
  isomorphic to `(H g₁, H g₂)`, and `exists_distinguished_chartSpecializationCone` (module
  `ChartSpecializationConeDistinguished`) applies. `exists_distinguished_of_iso` (module
  `Langlands.CategoryTheory.DerivedConeDistinguished`) transfers the conclusion.
- `exists_distinguished_localFourierKernel`: the local kernel `localFourierKernel ℓ ψ φ`,
  followed by the derived pullback along the projection `strictChartProjection` of the strict
  chart, sends the first two morphisms of a distinguished triangle to the first two morphisms of a
  distinguished triangle. The kernel is extension by zero, derived pullback, tensor product with
  the pullback of the Artin–Schreier kernel, and extension by zero (module `LocalFourier`). Each
  of these functors and the final pullback is triangulated. For the tensor product this is
  weil-conjectures' `DerivedCategory.isTriangulated_tensorRight`, with the commutation with shifts
  `DerivedCategory.commShiftTensorRight`. `exists_distinguished_map` applies to each step.

## Stalks

The stalk coefficient triangle `pointStalkCoefficientTriangle` (module `FourierFiniteCycleStalks`)
of a distinguished triangle is distinguished, and its cohomology gives the maps of stalk
cohomology `pointComplexMap`.

- `pointStalkCohomology_mono_epi`: let `x : Spec F ⟶ strictChartSpecial ι f` be a point with `F`
  a separably closed field, and `C₁ ⟶ C₂ ⟶ C₃` the first two morphisms `m₁`, `m₂` of a
  distinguished triangle on the strict special fibre. Suppose that `H⁰(C₃) = 0` and `H²(C₁) = 0`
  as cohomology sheaves. Then the degree-one map of stalk cohomology induced by `m₁` is a
  monomorphism and that induced by `m₂` is an epimorphism. By `isZero_pointStalkCohomology`
  (module `PointStalkVanishing`), the stalk cohomology of `C₃` in degree `0` and of `C₁` in
  degree `2` vanishes. Mathlib's homology sequence of a distinguished triangle
  (`DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff` and
  `epi_homologyMap_mor₂_iff`) gives the two properties.
- `pointStalkCohomology_shortExact`: under the same hypotheses, the first degree-one map is
  injective, the second is surjective, and the range of the first is the kernel of the second
  (`ModuleCat.mono_iff_injective`, `ModuleCat.epi_iff_surjective`, and the exactness
  `DerivedCategory.HomologySequence.exact₂` in the middle).

## Proof of the theorem

Let `k` be a finite field, `ℓ` a prime with `ringChar k ≠ ℓ` and `ψ ≠ 1`. The hypothesis
provides a system `S₀` with `IsLocalFourierConcentrated` for every phase and input. The theorem
takes `localFourierConeSystem k` as the system, not `S₀`. For a phase `φ` and a distinguished
triangle `a, b, c` of degree-zero lisse inputs `V₁ ⟶ V₂ ⟶ V₃`,
`exists_distinguished_localFourierKernel` and then `exists_distinguished_chartConeMaps` show
that the maps of local vanishing cycles induced by `a` and `b` are the first two morphisms of a
distinguished triangle on the strict special fibre. The second conjunct of
`IsLocalFourierConcentrated` gives `H⁰ = 0` for the vanishing cycles of `V₃` and `H² = 0` for
those of `V₁`. The closed pair `localFourierStrictPoint k` has residue field `strictResidueRing k`,
a separably closed field (`isField_strictResidueRing`, `isSepClosed_strictResidueRing`, module
`NearbyStalkInertia`). `pointStalkCohomology_shortExact` at that point is then the conclusion of
`IsLocalFourierExact`, since `localFourierStalkMap` is by definition the degree-one map of stalk
cohomology of these maps.

The proof uses neither the vanishing on the punctured special fibre nor the finite-model
condition of `IsLocalFourierConcentrated`.
