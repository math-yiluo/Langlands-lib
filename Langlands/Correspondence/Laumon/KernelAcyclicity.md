# Local acyclicity of the Fourier kernels on the target charts

The module states the two local acyclicity results behind Laumon's
computation of the vanishing cycles of the Fourier transform. These are
Laumon (1987), Proposition (2.3.2.1)(i), printed p. 160, at a finite target
point, and Proposition (2.3.3.1)(i), printed p. 161, at `∞'`. The second
rests on Laumon's Théorème (1.3.1.2), printed p. 146, which is Katz–Laumon
(1985), Théorème (2.4.4), printed p. 160. The first rests on SGA 4½,
*Th. finitude*, Corollaire 2.16, printed p. 243.

The two propositions are `FiniteFourierChartAcyclicityStatement` and
`InfiniteFourierChartAcyclicityStatement`. They are the two statements of the
row `KernelAcyclicity`. The other declarations of the module construct the
objects that appear in them.

## Charts and kernels

Write `A` and `A'` for the source and dual affine lines over the finite field
`k`, `D` and `D'` for their projective completions, and `B_K`, `B̄_K` for the
kernels of `FourierRealization` on `D × A'` and `D × D'`. On `A × A'` the kernel
is `pr^*K ⊗ Lψ(xx')`. It is extended by zero across `(D − A) × A'`, and then
across `D × ∞'`. Laumon writes it `pr^*(a_!K) ⊗ L(x.x')`. As in
`FourierTraitRestriction`, the input `K` is a bounded constructible complex on
`A` with coefficients `Λ = ℚ̄_ℓ`. Perverse inputs are a special case. The
Fourier shift is `[1]` on the kernel. `finiteFourierShiftedKernel` and
`infiniteFourierShiftedKernel` are `B_K[1]` and `B̄_K[1]`. These are the complexes
whose vanishing cycles Laumon considers in (2.3.2) and (2.3.3).

For a projection `p : X → Y` and a henselian trait `b : S → Y`, the arithmetic
chart is the pullback `X ×_Y S` over `S`. `fourierChartSpecial` is the special
fibre of its strict chart over the chosen strict trait, and
`fourierChartSpecialToArithmetic` maps it back to `X`. The kernel on the arithmetic
chart is the pullback of the shifted kernel along `X ×_Y S → X`:
`finiteFourierChartKernel` at the trait `S_a` of a finite point and
`infiniteFourierChartKernel` at the trait `S_∞` of `∞'`. The finite chart has
`X = D × A'` and `finiteFourierTargetTrait`, with the branch `a` in a finite
extension `κ` of `k`. The infinity chart has `X = D × D'` and
`infiniteFourierTargetTrait`. `finiteFourierChartVanishingCycles` and
`infiniteFourierChartVanishingCycles` apply `vanishingCycles`. This first pulls
the kernel back to the strict chart and then takes the cone of specialization
on the geometric special fibre.

The opens of the special fibres in the two statements are as follows.

- `finiteFourierAffineSpecialOpen` is `A × s̄_a`, the preimage of
  `A × A' ⊂ D × A'`.
- `infiniteFourierLisseSpecialOpen U` is `U × s̄_∞` for an open `U ⊆ A`, the
  preimage of `U` under the projection `infiniteFourierSpecialToSource` to the
  source projective line. The open `U` is embedded in `D` by the standard chart
  `x ↦ [x : 1]`. The source compactification also uses this chart, so `U` lies in
  the part of `D` where the kernel is `pr^*K ⊗ Lψ(xx')`.

## The finite chart

`FiniteFourierChartAcyclicityStatement` asserts that the restriction of the vanishing
cycles of `B_K[1]` to `A × s̄_a` is zero. This holds for every character `ψ`, every
finite extension `κ`, every branch `a ∈ κ` and every bounded constructible `K`. This
is Laumon's (2.3.2.1)(i). On `A × S_a` the kernel is the pullback of `K` from the
source tensored with the lisse sheaf `Lψ(xx')`. By *Th. finitude*, Cor. 2.16, the
constant family `A × S_a → S_a` is universally locally acyclic relative to the
pullback of any complex on `A`. Tensoring with a lisse sheaf preserves this, and
the vanishing cycles are zero at every point of local acyclicity. A point
of `A` where `K` is not lisse is included.

## The chart at infinity

`InfiniteFourierChartAcyclicityStatement` has three parts.

1. **The torsion kernel.** For a finite commutative ring `T` in which `#k` is
   invertible, `infiniteFourierTorsionKernel` is the Artin–Schreier sheaf
   `Etale.artinSchreierSheafOf` of the standard pairing `xx'` on `A × A'`. It is
   extended by zero by `Etale.openImmersionLowerShriek` along the open
   `A × A' ⊂ A × D'`. The open allows the dual coordinate to be infinite and
   leaves the source coordinate affine. The proposition `InfiniteFourierTorsionAcyclicity`
   asserts universal local acyclicity, through `Etale.IsLocallyAcyclicRelative`.
   After every base change `Y → D'`, the projection to `Y` is locally acyclic relative to
   the pulled-back abelian sheaf. At each geometric point the stalk maps
   isomorphically to the sections of the Milnor fibre, and the higher cohomology of
   the Milnor fibre vanishes. This is the definition in SGA 4½, *Th. finitude*, Déf. 2.12,
   printed p. 242, for a sheaf in degree `0`.

   This is Katz–Laumon (2.4.4), and Laumon (1.3.1.2) with `A₁ = A'`, `D₁ = D'` and
   `A₂ = A`. In both sources the base of the projection is the projective factor. Here
   that factor is `D'`, and the factors are written in Laumon's order `A × D'`.
   Katz–Laumon work with a finite local ring of residue characteristic `ℓ ≠ p` and a
   nontrivial character. Their argument for Théorème (2.4.1), pp. 156–159, uses the finite
   partial compactification of the Artin–Schreier covering `t^q − t = xy`, its
   splitting by characters in Lemme (2.4.2), p. 158, and a factorization near infinity
   into a radicial surjective map followed by a smooth map, p. 159. Remarque (2.4.3)
   and Théorème (2.4.4), pp. 159–160, record that the same argument gives universal
   strong local acyclicity. Since `#k` is a
   power of `p`, its invertibility in `T` says that every residue characteristic of `T`
   is different from `p`. The proposition requires some `c ∈ k` with `ψ(c) − 1` a
   unit of `T`. Then `ψ` is nontrivial in every residue field of `T`. A finite
   commutative ring is a finite product of local rings, so Katz–Laumon apply to each
   factor. For a nontrivial `ψ` with values in the integers of a finite extension of
   `ℚ_ℓ`, `ψ(c) − 1` is a unit there, and so in all its finite quotients. Katz and
   Laumon also prove the strong form, with `⊗ M` for every coefficient module `M`. The
   proposition states the comparison only for the sheaf itself.

2. **The special restriction.** For `ψ ≠ 1` and every `K`, the kernel `B̄_K[1]`,
   pulled back to the strict chart at `∞'`, restricts to zero on the special fibre
   `D × s̄_∞`. This is the identity `(pr^*(a_!K) ⊗ L(x.x')[1]) | D × ∞' = 0`
   that Laumon uses on p. 161 to identify nearby and vanishing cycles at `∞'`. It holds
   because `B̄_K` is extended by zero across `D × ∞'`.

3. **The lisse locus.** For `ψ ≠ 1`, let `U ⊆ A` be an open on which every
   cohomology sheaf `curveCohomologySheaf` of `K` restricts to a lisse sheaf
   (`IsAdicLisseSheaf`). Then the vanishing cycles of `B̄_K[1]` restrict to zero on
   `U × s̄_∞`. This is Laumon's (2.3.3.1)(i). In his statement `K` is perverse and `U`
   is the open where `K` is a lisse sheaf placed in degree `−1`. That is the special
   case where only `H^{−1}(K)` is nonzero on `U`. Laumon derives (i) from (1.3.1.2).
   For complexes with lisse cohomology the claim follows by dévissage on the
   cohomology sheaves.

The hypothesis `ψ ≠ 1` is needed in parts 1 and 3. For the trivial character the
kernel on `A × A'` is constant. Its zero extension has nearby cycles `Λ` along
`A × s̄_∞`, while its special restriction is zero, so the vanishing cycles there are
`Λ`. The finite chart needs no such hypothesis.

The torsion part is the finite-coefficient form of Laumon's (1.3.1.2), which
Katz–Laumon state for torsion sheaves. The adic part 3 is its consequence for the
actual chart kernel. The module states both and does not state a comparison between
them.

## Correspondence with the row

| Row item | Declaration |
| --- | --- |
| finite target, constant family tensored with the lisse kernel | `FiniteFourierChartAcyclicityStatement` |
| `∞'`, zero-extended Artin–Schreier kernel at torsion levels | `InfiniteFourierTorsionAcyclicity`, the first conjunct of `InfiniteFourierChartAcyclicityStatement` |
| `∞'`, zero special restriction of the kernel | second conjunct, first part |
| `∞'`, along `U × {∞'}` where `K` is lisse after a shift | second conjunct, second part |

## External declarations

The following weil-conjectures declarations are used directly in this module.
Each reports exactly `propext`, `Classical.choice` and `Quot.sound` under
`#print axioms`. So do both propositions of the module.

- Geometry: the compactification fields `AlgebraicGeometry.Compactification.Z`,
  `AlgebraicGeometry.Compactification.i` and
  `AlgebraicGeometry.Compactification.isOpenImmersion`; `AlgebraicGeometry.ProjectiveLine`;
  `AlgebraicGeometry.ProjectiveSpace.map`;
  `AlgebraicGeometry.Scheme.overProjectiveLine`; `AlgebraicGeometry.affineLine`;
  `AlgebraicGeometry.affineSpacePair`; and `AlgebraicGeometry.AffineSpace.stdPairing`.
  `AffineSpace`, `AffineSpace.map` and `AffineSpace.isPullback_map` are Mathlib.
- Torsion étale sheaves: `AlgebraicGeometry.Etale.artinSchreierSheafOf`,
  `AlgebraicGeometry.Etale.openImmersionLowerShriek`,
  `AlgebraicGeometry.Etale.upperStar` and
  `AlgebraicGeometry.Etale.IsLocallyAcyclicRelative`.
- Adic coefficients: `Profinite.padicAlgClRingObj`,
  `Profinite.padicAlgClCondensedRing`, `Profinite.isCommMonObj_padicAlgClRingObj`,
  `AlgebraicGeometry.ProEtale.condensedRingObj`,
  `AlgebraicGeometry.ProEtale.isCommMonObj_condensedRingObj`,
  `AlgebraicGeometry.ProEtale.BoundedConstructible` (the notation `Dᵇc(X)⟦Λ⟧`),
  `AlgebraicGeometry.ProEtale.IsAdicLisseSheaf`,
  `AlgebraicGeometry.ProEtale.adicUpperStar` (the notation `(g)^*ᵃ[ℓ]`),
  `AlgebraicGeometry.ProEtale.AdicSheaf`,
  `AlgebraicGeometry.ProEtale.adicConstantSheaf`,
  `AlgebraicGeometry.ProEtale.adicConstantSheaf.monObj` and
  `AlgebraicGeometry.WeilCoefficients`.
- Derived pullback and nearby cycles:
  `AlgebraicGeometry.ProEtale.CondensedRing.upperStar` (the notation `(f)^*⟦Λ⟧`),
  `AlgebraicGeometry.ProEtale.CondensedRing.upperStar_additive`,
  `AlgebraicGeometry.ProEtale.CondensedRing.preservesKFlatQuasiIso_upperStar`,
  `CategoryTheory.Functor.leftDerivedFunctor` (the notation `L(F)`),
  `CategoryTheory.Functor.PreservesKFlatQuasiIso`,
  `CategoryTheory.Abelian.HasFunctorialFlatResolution`,
  `HasDerivedCategory.ofIsGrothendieckAbelian`, and
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.total` and
  `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.i`.
- Instances found by elaboration for the monoidal, abelian and sheaf structures of
  the coefficient categories:
  `AddCommGrpCat.monoidalCategory`, `AddCommGrpCat.monoidalClosed`,
  `AddCommGrpCat.monoidalPreadditive`, `AddCommGrpCat.symmetricCategory`,
  `CategoryTheory.Mod.braidedCategory`, `CategoryTheory.Mod.instAbelian`,
  `CategoryTheory.Mod.instPreadditive`, `CategoryTheory.Mod.monoidalCategory`,
  `CategoryTheory.Mod.monoidalClosed`,
  `CategoryTheory.Mod.instMonoidalPreadditive_weilConjectures`,
  `CategoryTheory.Mod.instHasColimitsOfShapeOfPreservesColimitsOfShapeTensorLeft_weilConjectures`,
  `CategoryTheory.Sheaf.monObj_sheafCompose_obj`,
  `CategoryTheory.Sheaf.monoidalPreadditive`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall`,
  `CategoryTheory.GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall`,
  `CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology`,
  `CategoryTheory.GrothendieckTopology.isGrothendieckAbelian_sheaf_proEtTopology`,
  `CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall`,
  `ModuleCat.isGrothendieckAbelian_of_commRing`,
  `AlgebraicGeometry.ProEtale.sheafMonoidalCategory`,
  `AlgebraicGeometry.ProEtale.sheafBraidedCategory`,
  `AlgebraicGeometry.ProEtale.sheafSymmetricCategory`,
  `AlgebraicGeometry.ProEtale.sheafMonoidalClosed`,
  `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorLeft_sheaf`,
  `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorRight_sheaf`,
  `AlgebraicGeometry.ProEtale.preservesFiniteColimits_tensorLeft_sheaf`,
  `AlgebraicGeometry.ProEtale.upperStarFromPoint`,
  `AlgebraicGeometry.ProEtale.laxBraided_upperStarFromPoint`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules_grothendieck`,
  `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid`,
  `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory`,
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules`,
  `SheafOfModules.RingedCoefficientProjection.cachedSheafifyModules`,
  `SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules`,
  `finiteProperCache9` and `finiteProperCache11`.
- Private instances found by elaboration, grouped by defining module. Lean
  records each one under the name `_private.<module>.0.<name>`.
  - `WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage`:
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedModulePreadditive`,
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedExactSequential`,
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorLeftSequential` and
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorRightSequential`.
  - `WeilConjectures.AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness`:
    `AlgebraicGeometry.Scheme.proEtaleSiteSmall`.
  - `WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence`:
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_four`,
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_left` and
    `AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_right`.
  - `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools`:
    `AlgebraicGeometry.ProEtale.CondensedRing.modulesFlat`.
  - `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration`:
    `essentiallySmallSelfInstance`.
  - `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar`:
    `AlgebraicGeometry.ProEtale.CondensedRing.cachedCoequalizers`.
- Auxiliary proofs that Lean generated in weil-conjectures modules, listed by
  parent declaration and suffix:
  `Profinite.padicIntegersRingObj._proof_1`,
  `Profinite.padicIntegersRingObj._proof_2`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_1`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_2`,
  `AlgebraicGeometry.ProEtale.AdicSheaf._proof_1`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_1`,
  `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_2`,
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_1`,
  `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_2` and
  `AlgebraicGeometry.ProEtale.pointLowerStar._proof_1`.
  The parents `Profinite.padicIntegersRingObj` and
  `AlgebraicGeometry.ProEtale.pointLowerStar` are not themselves used directly.

As in `FourierRealization`, the module switches off the weil-conjectures
instances `CategoryTheory.sfbRegularAbMonoidal` and
`CategoryTheory.sfbRegularAbSymmetric`. For that monoidal structure on abelian
sheaves `Profinite.padicAlgClRingObj ℓ` is not a ring object. It also switches off
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, whose morphisms lie in
another universe. No term of the module uses these three instances. The
module uses no weil-conjectures theorem. The weil-conjectures theorem
`AlgebraicGeometry.Etale.smooth_localAcyclicity`, for smooth morphisms and constant
coefficients, also reports only the three axioms. It applies to the smooth pieces of
the Katz–Laumon factorization.

`infiniteKernelPlaneOpen` is the affine plane chart over the dual projective line. Its open immersion supplies the extension by zero in the torsion kernel.
