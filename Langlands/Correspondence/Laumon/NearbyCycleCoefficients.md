# Coefficient changes for nearby cycles on the strict charts

This module states how the nearby cycles of the strict charts behave under a change of the
coefficient ring. It treats the integral, torsion and rational levels of ℓ-adic coefficients.
Its two rows in §4.4 of `notes/henniart/laumon-local-fourier-weil-conjectures-design.md` are
`NearbyCycleCoefficients`. The first row's statements are `NearbyCyclesIntegralModelStatement`
and `NearbyCyclesReductionStatement`. The second row's statements are
`NearbyCyclesRationalizationStatement` and `NearbyCyclesCoefficientNaturalityStatement`. The
names are those of the design note. The module adds the definitions
`nearbyCyclesCoefficientMap`, `proEtSheafSymmetricCategory`, `coefficientChangeCompIso` and
`ladicRationalization`, which the statements need.

## Notation

Let `f : X ⟶ Spec A` be a chart and `ι : A →+* endStrictRing k` its base map into the strict
henselian ring `R^nr`. The strict chart `X^nr`, its projection `p = strictChartProjection ι f`
to `X` and its geometric special fibre `X^nr_s̄ = strictChartSpecial ι f` are those of the
module `Langlands.Correspondence.Laumon.NearbyCycles`. So is the model
`M = traitNearbyModel ι f`, with `Ψ_M = Li* Rj_* Lε*`. For a complex `B` on `X` with
coefficients `Λ`, `chartNearbyCycles Λ ι f B` is `Ψ(B) = Ψ_M(B^nr)`, where
`B^nr = strictChartPullback Λ ι f B = Lp* B`. Here `Λ` is a commutative ring object of
condensed abelian groups.

For a map `a : Λ ⟶ Λ'` of commutative condensed rings (`IsMonHom a`) and a scheme `Y`,
`T_a = L(Mod.extendScalars (coefficientMap a Y))` is the derived extension of scalars
`Λ'_Y ⊗ᴸ_{Λ_Y} -` on `D(Y_proét, Λ_Y)`. For a morphism of schemes `g`, the weil-conjectures
isomorphism `derivedUpperStarExtendScalarsIso a g` is `Lg* ⋙ T_a ≅ T_a ⋙ Lg*`. It needs no
flatness of `a`.

The ℓ-adic rings are those of weil-conjectures. `E = PadicAlgCl ℓ` is `ℚ̄_ℓ`. Its condensed ring
`Profinite.padicAlgClRingObj ℓ` has as sections over a profinite set the continuous maps into
some finite subextension, so it is the filtered colimit of the condensed finite extensions
`L ⊂ ℚ̄_ℓ`. For `L : PadicAlgCl.FiniteIntermediateField ℓ` the rings `𝒪_L` and `L` are
`Profinite.padicIntegersRingObj ℓ L.1` and `Profinite.continuousMapRingObj L.1`. The map
`padicIntegersRingObjToContinuousMapRingObj ℓ L` is `𝒪_L ⟶ L`. The map
`Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L` is `L ⟶ ℚ̄_ℓ`. For a subfield `E` of `ℚ̄_ℓ`,
`Profinite.padicIntegersRingObjToIntegersModPow ℓ E n` is the reduction `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ`.
`Profinite.padicIntegersRingObjToResidueField ℓ E` is the reduction `𝒪_E ⟶ 𝔽_E` modulo the
maximal ideal, that is, modulo the first power of a uniformizer.

## Definitions

- `nearbyCyclesCoefficientMap a f B : T_a Ψ_Λ(B) ⟶ Ψ_{Λ'}(T_a B)` is the coefficient
  comparison for nearby cycles of an arithmetic input. It is the Library comparison
  `chartNearbyCyclesCoefficientMap f a` at `B^nr`, of type `T_a Ψ_M(B^nr) ⟶ Ψ_M(T_a B^nr)`,
  followed by `Ψ_M` of `derivedUpperStarExtendScalarsIso a p` at `B`, which is
  `T_a(Lp* B) ≅ Lp*(T_a B)`. The first map is the weil-conjectures comparison
  `NearbyCyclesModel.extendScalarsComparison` of the model `M`. It composes the pullback
  isomorphism for `i`, the direct-image comparison
  `derivedUpperStarExtendScalarsPushHom a j : T_a Rj_* ⟶ Rj_* T_a` and the pullback
  isomorphism for `ε`. The direct-image comparison is the mate of the inverse of the pullback
  isomorphism for `j` under `Lj* ⊣ Rj_*`.
- `proEtSheafSymmetricCategory X` is the symmetric monoidal structure
  `sheafSymmetricCategory X` on sheaves of abelian groups on `X_proét`, with its braided
  structure given as `sheafBraidedCategory Ab X`. Only the way the structure is presented
  changes. The weil-conjectures instance `isCommMonObj_condensedRingObj` is stated for this
  braiding, and `coefficientChangeCompIso` uses the structure so that the commutativity of
  `condensedRingObj Λ X` is found.
- `coefficientChangeCompIso a b c hc Y : T_c ≅ T_a ⋙ T_b` is the transitivity isomorphism of
  derived extensions of scalars on `Y`, for coefficient changes with `a ≫ b = c`. It is
  `Mod.derivedExtendScalarsCompIso`, applied to the equality `coefficientMap_comp_eq a b c hc Y`.
- `ladicRationalization ℓ L X` is the rationalization `𝒪_L ⟶ L ⟶ ℚ̄_ℓ` of integral complexes on
  `X`. It is the composite of the derived extensions of scalars along the two maps.

## Statements

`NearbyCyclesIntegralModelStatement` (integral models). Let `X` be a noetherian scheme
(`IsNoetherian X` and `TopologicalSpace.NoetherianSpace X`). The finite data are a family of
objects and a separately listed family of arrows. The objects are bounded constructible
`ℚ̄_ℓ`-complexes `K_0, …, K_{n-1}` on `X`, indexed by `Fin n`. The arrows are morphisms
`g_r : K_{s(r)} ⟶ K_{t(r)}` for `r : Fin m`, with source and target indices `s r` and `t r`. No
relation among the arrows is imposed or asserted. Then there are:

- a finite extension `L` of `ℚ_ℓ` in `ℚ̄_ℓ`;
- complexes `K⁰_i` with `𝒪_L`-coefficients, each derived complete
  (`derivedCompleteIntegers`), bounded constructible and bounded below;
- isomorphisms `e_i` from the rationalization of `K⁰_i` to `K_i`;
- integral morphisms `g⁰_r : K⁰_{s(r)} ⟶ K⁰_{t(r)}`;
- one exponent `N`.

Under the `e_i`, the rationalization of each `g⁰_r` is `ℓ^N · g_r`. The `𝒪_L`-models are
common to the whole diagram: one field `L` and one denominator `ℓ^N` serve for all the objects
and morphisms. This is how integral models of the inputs of the charts are chosen, the Fourier
kernels among them. In Laumon (1987), (0.5), p. 134, the ℓ-adic complexes are those of the
derived category `D^b_c(X, ℚ̄_ℓ)` of Deligne. Its finite-level reductions are étale torsion
complexes, with torsion prime to the residue characteristic, of the kind treated in SGA 7 XIII,
2.1.1, pp. 98–99.

For a single object, the statement specializes the weil-conjectures theorem
`AlgebraicGeometry.ProEtale.CondensedRing.exists_derivedCompleteIntegers_iso_integralModel`.
That theorem gives a derived complete, bounded below, bounded constructible model over some
finite `L`. For a finite family, take the compositum of the fields and extend the models. The
morphisms are new. Each `K⁰_i` is bounded constructible, and the condensed ring `ℚ̄_ℓ` is the
filtered colimit of the finite extensions `L'` of `L`. So a morphism between rationalizations
comes from a morphism over some finite `L'` with `L'`-coefficients. This is the weil-conjectures
theorem `AlgebraicGeometry.ProEtale.exists_derivedExtendScalarsToPadicAlgCl_map_eq`
(`SixFunctors.ProEtale.ModuleObject.Colimit.TwoColimitHomSurj`), for bounded constructible
complexes on a noetherian space. Enlarge `L` to a common field for the finitely many arrows. Over
the fixed field, a morphism between the rationalizations of integral bounded constructible
complexes becomes integral after multiplication by a power of `ℓ`. This is
`AlgebraicGeometry.ProEtale.CondensedRing.continuousConstructible_clear_denominators`
(`AlgebraicGeometry.ContinuousConstructibleIntegralDenominators`). The maximum of the finitely
many exponents gives `ℓ^N`. The module `AlgebraicGeometry.CoefficientHeartIntegralMorphismCharts`
does the same denominator step for modules, in
`AlgebraicGeometry.ProEtale.CondensedRing.exists_extendScalars_map_eq_pow_nsmul`.

`NearbyCyclesReductionStatement` (reduction). The statement has two parts, for any subfield
`E` of `ℚ̄_ℓ`, any chart and any `𝒪_E`-complex `B` on `X`:

1. For every `n`, `nearbyCyclesCoefficientMap` along `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ` is an isomorphism, so
   `Ψ` commutes with reduction modulo `ℓⁿ` at every level.
2. If `E` is finite over `ℚ_ℓ` and `B` is bounded below, the comparison along `𝒪_E ⟶ 𝔽_E` is an
   isomorphism. This is the reduction modulo the first power of a uniformizer.

The statement asserts only these invertibilities. The compatibility of specialization with the
reductions is the specialization conjunct (part 2) of
`NearbyCyclesCoefficientNaturalityStatement`, which holds for every coefficient change. Together
the two say that `Ψ` and specialization commute with these reductions.

The classical sources work in a narrower setting. SGA 7 XIII, 2.1.1, pp. 98–99, defines the derived
nearby and vanishing cycles for bounded below étale complexes with torsion coefficients prime
to the residue characteristic. Their specialization triangle is (1.4.2.2), pp. 97–98. SGA 4½,
*Th. finitude*, takes coefficients in a left noetherian ring killed by an integer invertible on
the base (p. 233). In that setting Théorème 3.2, p. 244, gives the constructibility of the
sheaves `R^qΨ_η̄(F)` of a constructible sheaf on a scheme of finite type over a strictly local
trait. The ℓ-adic nearby cycles of Laumon (2.4.2)–(2.4.2.2), pp. 162–163, are formed from these
torsion nearby cycles. For a derived complete integral complex, the integral nearby cycles are
recovered from the reductions modulo `ℓⁿ`, by derived completeness and the canonical
homotopy-limit tower, together with the comparison with reduction stated here. The condensed
comparisons of this module are broader than the classical statements. They hold for every
pro-étale complex and every coefficient change of the stated kind, without torsion or étale
hypotheses.

The pullback isomorphisms in the comparison are invertible for any coefficient change. By
`NearbyCyclesModel.isIso_extendScalarsComparison`, invertibility reduces to the direct-image
comparison for `j` at `Lε*(B^nr)`. For `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ`, that comparison is the weil-conjectures
map `derivedLowerStarIntegersModPowReduction`. Here
`integersModPowReductionUpperStarIso` is `derivedUpperStarExtendScalarsIso`, and both maps are
the mate of its inverse. It is invertible for every morphism of schemes and every complex by
`isIso_derivedLowerStarIntegersModPowReduction`. For `𝒪_E ⟶ 𝔽_E` on bounded below complexes,
the comparison is invertible for every morphism by
`isIso_derivedUpperStarExtendScalarsPushHom_residueField_app`. These are the `Rj̄_*`
comparisons of the design row. The statement specializes them to the generic inclusion `j` of
the chart model.

`NearbyCyclesRationalizationStatement` (rationalization). For every finite `L`, every chart and
every bounded below `B`, the comparison along `𝒪_L ⟶ L` is an isomorphism. So is the
comparison along `L ⟶ ℚ̄_ℓ` for every bounded below `B` with `L`-coefficients. Combined with
transitivity, `Ψ` with `ℚ̄_ℓ`-coefficients of the rationalization of an integral complex is the
rationalization of the integral `Ψ`. Laumon (2.4.2.2), p. 163, is a statement about these
ℚ̄_ℓ-vanishing cycles. In (2.5.2), p. 165, the local Fourier transforms formed from them commute
with a constant field extension `k ⊂ k₁ ⊂ k̄`. The integral and finite-level nearby cycles they
come from are those of SGA 7 XIII, 2.1.1, pp. 98–99, with torsion prime to the residue
characteristic. Their finite-level constructibility is SGA 4½, *Th. finitude*, Théorème 3.2,
p. 244, under the coefficient hypothesis of p. 233.

The weil-conjectures inputs are `isIso_derivedPushHom_app_padicIntegers_of_isGE`, for
`𝒪_L ⟶ L`, and `isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`, for
`L ⟶ ℚ̄_ℓ`. They concern bounded below complexes and quasi-compact quasi-separated morphisms.
The generic inclusion `j` of the chart model is a base change of
`Spec Ω_s ⟶ Spec R^nr`, so it is affine and hence quasi-compact and quasi-separated.
`Lε*(B^nr)` is bounded below with `B`. Both theorems are about `derivedPushHom`, the mate of
the inverse of `derivedPullIso` (`derivedPushHom_eq_mateEquiv`). That is the flat version of
the pullback comparison. `derivedPullIso` is the left derived isomorphism of the underived
pullback isomorphism `pullIso a f` (`derivedPullIso_eq_leftDerivedFunctorCompNatIso`).
`derivedUpperStarExtendScalarsIso` is also induced by `pullIso a f`. The statement specializes
the two theorems through this identification of the two comparisons.

`NearbyCyclesCoefficientNaturalityStatement` (naturality). For every coefficient change
`a : Λ ⟶ Λ'` and every chart, four things hold.

1. The comparison is natural in `B`. For `g : B ⟶ B'`, it intertwines `T_a Ψ(g)` with
   `Ψ(T_a g)`.
2. Specialization commutes with the change of coefficients. The image under `T_a` of
   `nearbySpecialization Λ f B : Li* B^nr ⟶ Ψ(B)`, followed by the comparison, equals
   `nearbySpecialization Λ' f (T_a B)` precomposed with
   `T_a Li* B^nr ≅ Li* T_a B^nr ≅ Li*(T_a B)^nr`. These are the pullback isomorphisms for
   `i` and `p`. This is the square for the specialization units.
3. The comparison commutes with the arithmetic action. For `σ` in the Galois group of the
   generic closure preserving `ι`, `T_a` of `nearbyCyclesAction Λ f B σ hσ` followed by the
   comparison equals the following composite. First comes the pullback isomorphism along the
   special-fibre automorphism `strictChartSpecialGalois f σ hσ`. Then comes the pullback of the
   comparison along it. Last comes `nearbyCyclesAction Λ' f (T_a B) σ hσ`.
4. Transitivity. For `b : Λ' ⟶ Λ''` and `c = a ≫ b`, the comparison for `c`, followed by `Ψ`
   of the pulled-back transitivity isomorphism `T_c B ≅ T_b T_a B`, equals the following
   composite. It starts with the transitivity isomorphism on the special fibre. Then comes
   `T_b` of the comparison for `a`. Last comes the comparison for `b` at `T_a B`. This covers
   the transitions of the reduction tower `𝒪_E ⧸ ℓⁿ⁺¹ ⟶ 𝒪_E ⧸ ℓⁿ` and the rationalization
   `𝒪_L ⟶ L ⟶ ℚ̄_ℓ`.

The proofs reduce to weil-conjectures coherence results. The action square is the pullback
exchange square `NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app` for the model
automorphism. Pullback isomorphisms are composed along `p` by
`derivedUpperStarExtendScalarsIsoCompCoherence`. The specialization square is the last
conjunct of the Library statement `NearbySpecializationNaturalityStatement`, composed with the
pullback isomorphism for `p`.

Transitivity is a statement about the comparisons built from `derivedUpperStarExtendScalarsIso`
and its mate `derivedUpperStarExtendScalarsPushHom` for an arbitrary coefficient change. The
reductions modulo `ℓⁿ` are not flat, so the flat composition law `derivedPushHom_comp_app` does
not apply to them. The input is instead the composition law
`derivedUpperStarExtendScalarsIso_hom_app_of_coefficient_comp` for the pullback isomorphisms,
which holds for arbitrary coefficient changes. Apply it to the pullbacks along `i`, `ε` and
`p`. Apply it also to the generic inclusion `j`, and invert the pullback isomorphisms there. The
compatibility of mates with pasting along `Lj^* ⊣ Rj_*` then gives the composition law for
`derivedUpperStarExtendScalarsPushHom`. For the rational tower `𝒪_L ⟶ L ⟶ ℚ̄_ℓ`, which is flat,
`derivedPushHom_comp_app` applies once the two comparison maps are identified as above.

None of the statements involves a change of trait. SGA 4½, *Th. finitude*, Proposition 3.7,
p. 247, compares the pullback of the nearby-cycle sheaves with the nearby cycles of the
pulled-back sheaf for a surjective morphism of strictly local traits. It concerns étale sheaves
with torsion prime to the residue characteristic. The design row cites it for passing from the
chosen strict henselization to a standard complete strict trait, where the finite-level
finiteness theorems apply. That passage belongs to the proofs.

## External declarations

At weil-conjectures commit `a25955cde4f85f67bef3149a6efc3efe20c22132`, `#print axioms` reports
`[propext, Classical.choice, Quot.sound]` for each of the following declarations. The same
holds for the definitions and statements of this module.

- From `SixFunctors.ProEtale.ModuleObject`:
  `AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso`
  (`ChangeOfCoefficientsPull`), `AlgebraicGeometry.ProEtale.coefficientMap`
  (`ChangeOfCoefficients`), `AlgebraicGeometry.ProEtale.CondensedRing.coefficientMap_comp_eq`
  (`ChangeOfCoefficientsComp`), `AlgebraicGeometry.ProEtale.condensedRingObj` (`Basic`),
  `AlgebraicGeometry.ProEtale.derivedCompleteIntegers` (`DerivedComplete.Basic`),
  `Profinite.padicIntegersRingObjToResidueField` (`Reduction`) and
  `AlgebraicGeometry.ProEtale.CondensedRing.upperStar` (`UpperLowerStar.Defs`).
- From `CategoryTheory.ModuleObjects`: `CategoryTheory.Mod.extendScalars` (`ExtendScalars`),
  `CategoryTheory.Mod.derivedExtendScalarsCompIso` (`DerivedExtendScalarsComp`) and
  `AlgebraicGeometry.ProEtale.padicIntegersRingObjToContinuousMapRingObj`
  (`EllAdicRationalization`).
- From `CategoryTheory.RingObjects`: `Profinite.padicIntegersRingObj` and
  `Profinite.padicAlgClRingObj` (`Condensed.EllAdic`),
  `Profinite.padicSubfieldRingObjToPadicAlgCl` (`Condensed.FiniteSubextension`),
  `Profinite.continuousMapRingObj` (`Condensed.ContinuousMap`),
  `Profinite.padicIntegersRingObjToIntegersModPow` (`Condensed.IntegersModPow`) and
  `PadicAlgCl.FiniteIntermediateField` (`EllAdic`).
- `AlgebraicGeometry.ProEtale.sheafBraidedCategory` and
  `AlgebraicGeometry.ProEtale.sheafSymmetricCategory` are from
  `CategoryTheory.GrothendieckAbelian.Monoidal.Defs`.
  `HasDerivedCategory.ofIsGrothendieckAbelian` from
  `CategoryTheory.GrothendieckAbelian.HasDerivedCategory` is the local derived-category
  instance. `CategoryTheory.sfbRegularAbMonoidal` and `CategoryTheory.sfbRegularAbSymmetric` are
  the instance names in the elaboration attribute.
- `AlgebraicGeometry.ProEtale.boundedConstructible` is from
  `ConstructibleSheaf.ProEtaleModule.DerivedCategory`.
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles` and `.i` are from
  `SixFunctors.NearbyCycles.Basic`. `CategoryTheory.Functor.leftDerivedFunctor` is from
  `CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs`.

The theorems named above as what the statements specialize are all in the namespace
`AlgebraicGeometry.ProEtale.CondensedRing`. At the same commit, `#print axioms` reports
`[propext, Classical.choice, Quot.sound]` for each of them:

- `exists_derivedCompleteIntegers_iso_integralModel`
  (`SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.IntegralModelAmbient`);
- `isIso_derivedLowerStarIntegersModPowReduction`
  (`SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionPullCompatible`);
- `isIso_derivedUpperStarExtendScalarsPushHom_residueField_app`
  (`SixFunctors.ProEtale.ModuleObject.PushResidueFinal`);
- `NearbyCyclesModel.isIso_extendScalarsComparison` and
  `NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app`
  (`SixFunctors.NearbyCycles.KunnethCoefficientChange`);
- `isIso_derivedPushHom_app_padicIntegers_of_isGE`
  (`SixFunctors.ProEtale.ModuleObject.PushIntegralDerivedIso`);
- `isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`
  (`SixFunctors.ProEtale.ModuleObject.PushPadicSubfieldFinite`);
- `derivedPushHom_eq_mateEquiv` (`SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsMate`);
- `derivedPullIso_eq_leftDerivedFunctorCompNatIso`
  (`SixFunctors.ProEtale.ModuleObject.DerivedPullIsoCompNatIso`);
- `derivedUpperStarExtendScalarsIsoCompCoherence`
  (`SixFunctors.ProEtale.ModuleObject.NonFlatPullFac`);
- `derivedPushHom_comp_app` (`SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsComp`);
- `derivedUpperStarExtendScalarsIso_hom_app_of_coefficient_comp`
  (`WeilSheaf.SmoothPurityCoefficientPullComp`);
- `exists_extendScalars_map_eq_pow_nsmul`
  (`AlgebraicGeometry.CoefficientHeartIntegralMorphismCharts`);
- `continuousConstructible_clear_denominators`
  (`AlgebraicGeometry.ContinuousConstructibleIntegralDenominators`).

In the namespace `AlgebraicGeometry.ProEtale`,
`exists_derivedExtendScalarsToPadicAlgCl_map_eq`
(`SixFunctors.ProEtale.ModuleObject.Colimit.TwoColimitHomSurj`) also reports
`[propext, Classical.choice, Quot.sound]`.

The Library declarations used are `chartNearbyCyclesCoefficientMap` and
`nearbySpecialization` (`Langlands.Correspondence.Laumon.NearbySpecialization`). They also
include `traitNearbyModel`, `chartNearbyCycles`, `strictChartPullback`,
`strictChartProjection`, `strictChartSpecial`, `strictChartSpecialGalois` and
`nearbyCyclesAction` (`Langlands.Correspondence.Laumon.NearbyCycles`), then `endStrictRing`,
`endGenericClosure` and `endField` (`Langlands.Correspondence.Laumon.Traits`), and
`strictRingGalois` (`Langlands.Correspondence.Laumon.StrictTargetTrait`). Mathlib supplies
`CategoryTheory.MonObj`, `CategoryTheory.IsCommMonObj` and `CategoryTheory.IsMonHom`,
`AlgebraicGeometry.IsNoetherian`, `TopologicalSpace.NoetherianSpace`, `PadicAlgCl`,
`AlgebraicGeometry.Scheme.ProEt.topology` and `DerivedCategory.IsGE`.
