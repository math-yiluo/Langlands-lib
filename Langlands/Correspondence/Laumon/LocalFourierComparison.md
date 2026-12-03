# Comparison, concentration and exactness of the local Fourier transforms

This module gives the two `LocalFourierComparison` rows of the [design note](../../../notes/henniart/laumon-local-fourier-weil-conjectures-design.md), §4.5. The first row contains the chart comparison, concentration and exactness statements. The second gives the phase at the finite origin for a perverse input, through the specialization triangle at the origin. The coefficient realization is `Λ = Profinite.padicAlgClRingObj ℓ`, for a finite field `k` and a prime `ℓ ≠ char k`. The arithmetic actions are those of `Gal(endGenericClosure k/endField k)` of the punctured target trait, through compatible systems of maps on the chosen vanishing cycles.

## Conventions

Laumon's Lemme (2.4.2.1), printed p. 162, compares the global kernel `B̄_K[1]` of a perverse representative `K` of `V` with the unshifted local kernel of `V`. The input carries the perverse shift `[1]`, the global kernel the Fourier shift `[1]`. Global degree `n` corresponds to local degree `n + 2`, and global degree `−1` carries the local transform. The module uses these conventions. The global kernel `localFourierGlobalKernelFunctor` is on objects `finiteFourierChartKernel ℓ ψ 0` for the phase `(∞,0')` and `infiniteFourierChartKernel ℓ ψ` for the two others, and its vanishing cycles `localFourierGlobalVanishingCycles` are `finiteFourierChartVanishingCycles` and `infiniteFourierChartVanishingCycles`. The local kernel is the unshifted kernel of `LocalFourier`. The two shifts enter through the kernel identification, which shifts the source restriction by `[−1]` and the local kernel by `[2]`, and through a shift comparison of the local vanishing-cycles triangles. [Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Shifts

`chartNearbyShiftIso` is the composite of the shift compatibilities of `Lε^*`, `Rj_*` and `Li^*`, an identification `Ψ(K[n]) ≅ Ψ(K)[n]`. `IsChartVanishingShift K n θ` requires `θ : Φ(K[n]) ⟶ Φ(K)[n]` to be invertible and to be the third component of a morphism from the vanishing-cycles triangle of `K[n]` to the shift (`Triangle.shiftFunctor`) of the triangle of `K`. The first two components of that morphism are the shift compatibility of `Li^*` and `chartNearbyShiftIso`. The statements use `n = 2`, for which the signs of the shifted triangle are trivial. `pointStalkShiftIso` is the composite of the shift compatibilities of `Lx^*`, of the derived pushforward to `Spec ℤ` and of the derived sections, an identification of the stalk complex of `C[n]` with the shift of the stalk complex of `C`.

## Global representatives

Fix an additive character `ψ` and a lisse `ℚ̄_ℓ`-sheaf `V` on the punctured source trait, with `localFourierInput ℓ V` its complex in degree zero. `LocalFourierRepresentative K V φ` is the type of the following identifications for an arithmetic bounded constructible complex `K` on `𝔸¹_k`.

| Phase | Global chart | Identification |
|---|---|---|
| `(0,∞')` | The projective-line family over the infinity trait | Restriction of `K` to the origin trait `≅ (j_! V)[1]` |
| `(∞,0')` | The projective-line family over the finite trait at `0'` | Restriction of `K` to the punctured infinity trait `≅ V[1]` |
| `(∞,∞')` | The projective-line family over the infinity trait | Restriction of `K` to the punctured infinity trait `≅ V[1]` |

A lisse sheaf on `𝔾_m` placed in degree `−1` and extended by zero to `𝔸¹_k` has these restrictions when its monodromy at the designated end is `V`. The monodromy compatibility of `canonicalExtension` in the module `CanonicalExtension` supplies such a sheaf from a Katz–Gabber retraction and the input representation. The statement applies to every `K` and every identification. `LocalFourierRepresentative.sourceIso` identifies the source restriction with `(j_! V)[1]`. For the infinite source it uses the shift compatibility of `Dj_!`. `LocalFourierRepresentative.shiftedSourceIso` identifies its shift by `[−1]` with `j_! V`.

## The chart comparison

`localFourierGlobalChartMap` is the map from the product of end traits to the global chart defined by their coordinate maps over `Spec k`. It uses the projective space pullback square and the pullback along the target trait. The local closed pair maps to `localFourierGlobalPoint`, whose strict lift is `localFourierGlobalStrictPoint`. The latter is the stalk at source `0` or `∞` and target `s̄'`. The map of charts is weakly étale because it is the product over the target with the source henselization into the appropriate open of the projective line.

`localFourierSourceRestriction` restricts `K` to the origin trait `T` along `endTraitToChart` for the finite source. For the infinite source it restricts `K` to `η` along `puncturedEndToLine` and extends by zero to `T`. `localFourierTraitKernel` applies the local kernel construction of `LocalFourier` to a complex on `T`, and `localFourierKernel` is its composite with `Dj_!` (`localFourierKernel_eq`). `LocalFourierKernelIdentification` is the type of natural isomorphisms, in `K`, from the pullback of the shifted global kernel along the map of charts to the local kernel of the source restriction shifted by `[−1]`, shifted by `[2]`. Such an identification comes from the coordinates of the three phases. The preimage of `𝔸 × 𝔸'` in `T ×_k T'` is the domain `U_φ` of the phase. Extension by zero commutes with pullback along the resulting open square. The Fourier pairing pulls back to `t/t'`, `t'/t` or `1/(tt')`. On `U_φ` the pullback of `K` is the pullback of its source restriction, because `U_φ` lies over `η` when the source is infinite. The local kernel functor commutes with the shifts. `localFourierStrictKernelIso` combines the identification with a map `d` from the shifted source restriction, on the strict local chart, and with the shift compatibility of the pullback to the strict chart.

`LocalFourierChartExchange` is the type of morphisms from the pullback of the global vanishing-cycles triangle along the map of strict special fibres to the local vanishing-cycles triangle of the pulled-back global kernel. `IsLocalFourierChartExchange` requires its first two components to be the special-fibre pullback comparison and the nearby-cycles pullback exchange of the morphism of strict chart models `traitNearbyModelMap`, and its third component to be invertible. This is the weakly étale exchange of vanishing cycles. `localFourierChartComparison` is the third component, followed by the local system's map of vanishing cycles of `localFourierStrictKernelIso`, followed by a shift comparison `θ`. It maps the pullback of the global vanishing cycles to `Φ` of the local kernel shifted by `[2]`. `IsLocalFourierChartEquivariant` requires a map of this kind to intertwine the arithmetic actions on the strict local special fibre. For each `σ` there is a commutative square of the maps of special fibres and their Galois automorphisms. Through the pullback comparison of this square, the pulled-back action of the global system corresponds to the shift by `[2]` of the action of the local system. `localFourierStrictPoint_comp` shows that the local closed pair lies over `localFourierGlobalStrictPoint`.

`LocalFourierChartComparisonStatement` asserts, for every `ψ` and phase, that the map of charts is weakly étale. It also asserts the existence of a compatible system on the global chart (`VanishingCyclesMaps.IsSystem`), a `LocalFourierSystem` on the local chart and a natural kernel identification, with the following property for every `K`. There is an exchange satisfying `IsLocalFourierChartExchange`. For every `V` and representative `e` there is a shift comparison `θ` of the local vanishing cycles satisfying `IsChartVanishingShift` such that the comparison built from `e.shiftedSourceIso` is an isomorphism and satisfies `IsLocalFourierChartEquivariant`. Its stalk at the closed pair in degree `−1` is thus identified with the local transform of `V`, through `pointStalkShiftIso` and the degree shift of cohomology. This is Laumon's (2.4.2.1)(i)–(iii). [Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Support and exactness

`LocalFourierConcentrationStatement` gives the support and degree of Proposition (2.4.2.2), printed p. 163, for `ψ ≠ 1`. The unshifted local vanishing cycles restrict to zero on `η ×_k s̄'`, the complement of the closed pair in the strict special fibre, and all their cohomology sheaves outside degree `1` vanish. For one `LocalFourierSystem`, chosen before the phase and the input, the degree-one stalk with the action `localFourierStalkAction` of that system is a continuous finite-model representation in the sense of `IsContinuousFiniteModelStalk` of `NearbyCycleContinuity`. The support and concentration in Laumon follow from global representatives, the preceding comparison, the finite chart calculation of (2.3.2.1) and the stationary phase at infinity of (2.3.3.1).

`LocalFourierExactStatement` expresses the three exactness claims of (2.4.3)(i)(a), (ii)(a), (iii)(a), printed pp. 163–164, proved in (2.5.1), printed p. 165. A short exact sequence of degree-zero lisse inputs is expressed by the distinguished triangle on those objects with its connecting arrow to the shift. The induced maps on the actual unshifted degree-one stalks form a short exact sequence. The first map is injective, the second is surjective, and the range of the first equals the kernel of the second. The maps are `localFourierStalkMap` for one `LocalFourierSystem`, chosen before the phase and the inputs, whose maps on vanishing cycles are functorial. The cohomology sequence of the local kernels and vanishing cycles gives these assertions using their concentration. [Laumon 1987, (2.4.2.2) and (2.5.1)](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## The phase at the finite origin

`LocalFourierOriginPhaseFromVanishingCyclesStatement` concerns `K` on `𝔸¹_k` whose Weil realization is curve-perverse, with `ψ ≠ 1`. `localFourierOriginRestriction` is the restriction of `K` to the rational origin trait, and the specialization triangle of `TraitSpecialization` is applied to it. `IsLocalFourierOriginPhase` asserts the two invertibilities and `IsTraitSpecializationTriangle`. It asserts that the arithmetic generic cone `C` of the triangle is isomorphic, by some `c`, to `V[1]` for a lisse sheaf `V` on the punctured source trait. By `TraitSpecialization`, `C` is the arithmetic identity vanishing cycles of the perverse restriction, so `V` is its cohomology in degree `−1`. There is an exchange satisfying `IsLocalFourierChartExchange` for the shifted infinity-chart kernel of `K`, and a shift comparison `θ` of the local vanishing cycles of `V`. Let `q` be the specialization quotient `K_T → j_! C`, followed by `j_! c`, shifted by `[−1]`, and identified with `j_! V` through the shift compatibility of `Dj_!`. The map `d` is formed in three steps. It is the stalk at the closed pair, in degree `−1`, of the comparison `localFourierChartComparison` built from `q`. It is followed by `pointStalkShiftIso` and by the degree shift of cohomology from degree `−1` of a complex shifted by `[2]` to degree `1`. The predicate asserts that `d` is an isomorphism from degree `−1` of the stalk of `infiniteFourierChartVanishingCycles ℓ ψ K` at the origin onto `localFourierZeroInfinity ℓ ψ V`. It also asserts that `d` intertwines the global arithmetic action with `localFourierZeroInfinityAction`. The actions come from compatible systems on the global infinity chart, on the local chart and on the identity chart of the origin trait, all chosen before `K`.

The comparison is the finite-source specialization argument of Fu (2014), Lemma 4.1, printed pp. 112–113, applied to Laumon's stationary phase (2.3.3.1), printed p. 161. Apply the shifted kernel to the specialization triangle. The special restriction on the target vanishes by extension by zero. Laumon (1.3.1.2), printed p. 146, gives the acyclicity that kills the term pulled back from the closed source fibre at the closed pair. Fu applies it on torsion coefficient models. The third term is the kernel of `(j_! V)[1]`, and the two shifts take its degree `−1` stalk to the degree-one stalk of the unshifted local kernel. This formulation keeps the closed-fibre term in the identity specialization. It therefore applies when `K` has a nonzero stalk at the origin, as needed in the inversion argument of (2.5.6), printed p. 169. The equivariant specialization underlying this comparison is SGA 7 XIII (1.4.2.2), printed pp. 97–98. [Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/), [Fu 2014](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2014/0021/0001/MRL-2014-0021-0001-a008.pdf)

## External declarations

The inventory lists the direct constants from weil-conjectures in the types and values of this module's declarations, including elaborated instances and auxiliary declarations. The axiom column uses the dependency collection underlying `#print axioms`. The module's declarations use only `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Module | Axioms |
|---|---|---|
| `AddCommGrpCat.hasFunctorialFlatResolution` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AddCommGrpCat.monoidalCategory` | `WeilConjectures.CategoryTheory.RingObjects.Ab` | `[propext, Classical.choice, Quot.sound]` |
| `AddCommGrpCat.monoidalClosed` | `WeilConjectures.CategoryTheory.RingObjects.Ab` | `[propext, Classical.choice, Quot.sound]` |
| `AddCommGrpCat.monoidalPreadditive` | `WeilConjectures.CategoryTheory.RingObjects.Ab` | `[propext, Classical.choice, Quot.sound]` |
| `AddCommGrpCat.symmetricCategory` | `WeilConjectures.CategoryTheory.RingObjects.Ab` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.Compactification.Z` | `WeilConjectures.Compactification.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.Compactification.overObj` | `WeilConjectures.Compactification.Over` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.BoundedConstructible` | `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.commSq_i` | `WeilConjectures.SixFunctors.NearbyCycles.Exchange` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.pullbackExchange` | `WeilConjectures.SixFunctors.NearbyCycles.Exchange` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.Hom.total` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.generic` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.i` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.j` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_1` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_13` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_15` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_16` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_17` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_18` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_19` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_2` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_20` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_21` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_22` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_23` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_24` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_27` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_28` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_3` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_34` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_35` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_36` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_4` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_5` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles._proof_7` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.total` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.ε` | `WeilConjectures.SixFunctors.NearbyCycles.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.commShift_leftDerivedUpperStar` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.commShift_rightDerivedLowerStar` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingCoefficientSections` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_2` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_3` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_6` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.condensedRingScalarSections._proof_9` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarComp` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq` | `WeilConjectures.SixFunctors.NearbyCycles.HomComp` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar_additive` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.openImmersionLowerShriek` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.openImmersionLowerShriek_additive` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.preservesFiniteColimits_openImmersionLowerShriek` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.preservesFiniteLimits_openImmersionLowerShriek` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.preservesKFlatQuasiIso_upperStar` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.supportModules` | `WeilConjectures.AlgebraicGeometry.CondensedClosedSupportAdjunction` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_1` | `WeilConjectures.AlgebraicGeometry.CondensedClosedSupportAdjunction` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_2` | `WeilConjectures.AlgebraicGeometry.CondensedClosedSupportAdjunction` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.supportModules_grothendieck` | `WeilConjectures.AlgebraicGeometry.CondensedClosedSupportAdjunction` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.upperStar` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.CondensedRing.upperStar_additive` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.LisseSheaf` | `WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromy` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid` | `WeilConjectures.AlgebraicGeometry.InternalSectionTotalComparison` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory` | `WeilConjectures.AlgebraicGeometry.SectionRepresentativeTensorArrow` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal` | `WeilConjectures.AlgebraicGeometry.SectionRepresentativeTensorArrow` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.QuotientChange.Modules` | `WeilConjectures.AlgebraicGeometry.InternalDerivedScalarComparisons` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_1` | `WeilConjectures.AlgebraicGeometry.InternalDerivedScalarComparisons` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_2` | `WeilConjectures.AlgebraicGeometry.InternalDerivedScalarComparisons` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.boundedConstructible` | `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.boundedConstructible._proof_1` | `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.boundedConstructible._proof_2` | `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.boundedConstructible._proof_3` | `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.boundedConstructible._proof_5` | `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.condensedRingObj` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.hasFunctorialFlatResolution_sheaf` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.FlatResolution` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.isCommMonObj_condensedRingObj` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.laxBraided_upperStarFromPoint` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.pointLowerStar._proof_1` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorLeft_sheaf` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorRight_sheaf` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.preservesFiniteColimits_tensorLeft_sheaf` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.sheafBraidedCategory` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.sheafMonoidalCategory` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.sheafMonoidalClosed` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.sheafSymmetricCategory` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.specZ` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.toSpecZ` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProEtale.upperStarFromPoint` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProjectiveLine` | `WeilConjectures.AlgebraicGeometry.ProjectiveSpace` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProjectiveLine.affineChart` | `WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Charts` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProjectiveLine.affineChart_over` | `WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Charts` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProjectiveSpace` | `WeilConjectures.AlgebraicGeometry.ProjectiveSpace` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProjectiveSpace.isPullback_map` | `WeilConjectures.AlgebraicGeometry.ProjectiveSpace` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProjectiveSpace.map` | `WeilConjectures.AlgebraicGeometry.ProjectiveSpace` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProjectiveSpace.over` | `WeilConjectures.AlgebraicGeometry.ProjectiveSpace` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProjectiveSpace.standardOpen` | `WeilConjectures.AlgebraicGeometry.ProjectiveSpace.OfSections` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProjectiveSpace.standardOpenIso` | `WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Charts` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.ProjectiveSpace.standardOpenIso_inv_ι_over` | `WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Charts` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.Scheme.overProjectiveLine` | `WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineOver` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.Scheme.overProjectiveLineProj` | `WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineOver` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.WeilComplex` | `WeilConjectures.WeilSheaf.Category` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.WeilComplex.IsCurvePerverse` | `WeilConjectures.DeligneLaumon.AffineLine.Perverse` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.affineLine` | `WeilConjectures.Mathlib.AlgebraicGeometry.AffineSpace` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.affineLine.isoSpecPolynomial` | `WeilConjectures.AlgebraicGeometry.AffineSpace.PolynomialMap` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.affineLine.isoSpecPolynomial_inv_over` | `WeilConjectures.AlgebraicGeometry.AffineSpace.PolynomialMap` | `[propext, Classical.choice, Quot.sound]` |
| `AlgebraicGeometry.instCategoryWeilComplex` | `WeilConjectures.WeilSheaf.Category` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Abelian.HasFunctorialFlatResolution` | `WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Abelian.HasKInjectiveResolutions` | `WeilConjectures.FromJoel.Algebra.Homology.DerivedCategory.DerivabilityStructureKInjectives` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.BraidedCategory.preservesColimitsOfShape_flip_curriedTensor_obj` | `WeilConjectures.Mathlib.CategoryTheory.Monoidal.Braided.Basic` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Functor.PreservesKFlatQuasiIso` | `WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Functor.instCommShiftDerivedCategoryRightDerivedFunctorInt` | `WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Functor.leftDerivedFunctor` | `WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Functor.rightDerivedFunctor` | `WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.HasSheafify` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.HasSheafify` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.isGrothendieckAbelian_sheaf_proEtTopology` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Sheaf` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_1` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_2` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall` | `WeilConjectures.CategoryTheory.InternalSectionTensorComparison` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.braidedCategory` | `WeilConjectures.CategoryTheory.ModuleObjects.Symmetric` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.hasExactColimitsOfShape_int` | `WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalars` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.hasFunctorialFlatResolution` | `WeilConjectures.CategoryTheory.ModuleObjects.GrothendieckAbelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instAbelian` | `WeilConjectures.CategoryTheory.Monoidal.Mod.Abelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instHasColimitsOfShapeOfPreservesColimitsOfShapeTensorLeft_weilConjectures` | `WeilConjectures.CategoryTheory.Monoidal.Mod.Limits` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instIsGrothendieckAbelian_weilConjectures` | `WeilConjectures.CategoryTheory.ModuleObjects.GrothendieckAbelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instMonoidalPreadditive_weilConjectures` | `WeilConjectures.CategoryTheory.ModuleObjects.Monoidal` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instPreadditive` | `WeilConjectures.CategoryTheory.Monoidal.Mod.Abelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.instPreservesFiniteColimitsTensorLeft_weilConjectures` | `WeilConjectures.CategoryTheory.Monoidal.Mod.Abelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.monoidalCategory` | `WeilConjectures.CategoryTheory.ModuleObjects.Monoidal` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.monoidalClosed` | `WeilConjectures.CategoryTheory.ModuleObjects.GrothendieckAbelian` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Mod.regularEndRingHom` | `WeilConjectures.CategoryTheory.ModuleObjects.RegularEnd` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.MonObj.Γ` | `WeilConjectures.Mathlib.CategoryTheory.Monoidal.Conv` | `[]` |
| `CategoryTheory.MonObj.Γ.instCommRing` | `WeilConjectures.Mathlib.CategoryTheory.Monoidal.Conv` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.MonObj.Γ.instRing` | `WeilConjectures.Mathlib.CategoryTheory.Monoidal.Conv` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Sheaf.monObj_sheafCompose_obj` | `WeilConjectures.CategoryTheory.RingObjects.RingPresheaf` | `[propext, Classical.choice, Quot.sound]` |
| `CategoryTheory.Sheaf.monoidalPreadditive` | `WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal` | `[propext, Classical.choice, Quot.sound]` |
| `HasDerivedCategory.ofIsGrothendieckAbelian` | `WeilConjectures.CategoryTheory.GrothendieckAbelian.HasDerivedCategory` | `[propext, Classical.choice, Quot.sound]` |
| `ModuleCat.isGrothendieckAbelian_of_commRing` | `WeilConjectures.Mathlib.Algebra.Category.ModuleCat.AB` | `[propext, Classical.choice, Quot.sound]` |
| `Profinite.isCommMonObj_padicAlgClRingObj` | `WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic` | `[propext, Classical.choice, Quot.sound]` |
| `Profinite.padicAlgClCondensedRing` | `WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic` | `[propext, Classical.choice, Quot.sound]` |
| `Profinite.padicAlgClRingObj` | `WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic` | `[propext, Classical.choice, Quot.sound]` |
| `Profinite.padicIntegersRingObj._proof_1` | `WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic` | `[propext, Classical.choice, Quot.sound]` |
| `Profinite.padicIntegersRingObj._proof_2` | `WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic` | `[propext, Classical.choice, Quot.sound]` |
| `SheafOfModules.RingedCoefficientProjection.cachedSheafifyModules` | `WeilConjectures.Algebra.Homology.RingedCoefficientProjection.RingedCoefficientProjectionDataSupplement` | `[propext, Classical.choice, Quot.sound]` |
| `SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules` | `WeilConjectures.Algebra.Homology.RingedCoefficientProjection.RingedCoefficientProjectionDataSupplement` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedExactSequential` | `WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedModulePreadditive` | `WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorLeftSequential` | `WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorRightSequential` | `WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness.0.AlgebraicGeometry.Scheme.proEtaleSiteSmall` | `WeilConjectures.AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence.0.AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_four` | `WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence.0.AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_left` | `WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence.0.AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_right` | `WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools.0.AlgebraicGeometry.ProEtale.CondensedRing.modulesFlat` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration.0.essentiallySmallSelfInstance` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration` | `[propext, Classical.choice, Quot.sound]` |
| `_private.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedCoequalizers` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar` | `[propext, Classical.choice, Quot.sound]` |
| `finiteProperCache11` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteProperBaseChange` | `[propext, Classical.choice, Quot.sound]` |
| `finiteProperCache9` | `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteProperBaseChange` | `[propext, Classical.choice, Quot.sound]` |
