# The tame infinity chart in Laumon's local Fourier transform

Let \(k\) be a finite field, \(E=\overline{\mathbf Q}_\ell\) with
\(\ell\ne\operatorname{char} k\), and \(\psi\) a nontrivial additive
character of \(k\). Take an integer \(n>0\), a primitive \(n\)-th
root of unity in \(k\), and a nontrivial character \(\chi\) of
\(\mathbf Z/n\) with values in \(E\). The chosen root identifies
\(\mathbf Z/n\) with the deck transformations of the degree-\(n\)
Kummer cover. The lines \(\mathcal K_\chi\) and \(\mathcal L_\psi\)
are the Kummer and Artin–Schreier lines in the arithmetic Fourier
normalization.

## Arithmetic generic direct image

Write \(t=1/x\) and \(t'=1/x'\) at the two infinities. Over the
arithmetic target trait \(S'\), `tameInfinityBlowUpMap` is the affine
chart \(h(t,t')=(y,t')=(tt',t')\) between the \(t\)-line and the
\(y\)-line. `tameInfinityBlowUpGenericMap` is its restriction to the
arithmetic generic point \(\eta'\). The original kernel
`tameInfinityKernel` is the extension by zero of
\(\mathcal K_\chi(t)\otimes\mathcal L_\psi(1/(tt'))\) from the open
\(tt'\ne 0\). The lines are in degree zero.

`TameFourierGenericDirectImageStatement` gives an isomorphism on the
arithmetic generic fibre

\[
 R h_{\eta',*}(\mathcal K|_{\eta'}) \simeq
 \operatorname{pr}_y^*j_{y,!}
   (\mathcal K_\chi(y)\otimes\mathcal L_\psi(1/y))
 \otimes \operatorname{pr}_{\eta'}^*\mathcal K_\chi(1/t').
\]

Here \(\mathcal K\) is the original zero-extended kernel, \(j_y\) is
the open \(y\ne 0\) of the \(y\)-line over \(k\), and all functors
in the formula act on the derived categories of condensed coefficient
modules. On the generic fibre \(t'\) is a unit. Substituting
\(t=y/t'\) gives the two Kummer factors by multiplicativity and changes
the Artin–Schreier argument to \(1/y\). The generic factor over
\(\eta'\) is pulled back along the inverse coordinate \(1/t'\), with
its arithmetic monodromy. [Laumon 1987, proof of (2.5.3.1), printed
p. 166](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Nearby stalks at the two chart origins

`TameFourierInfinityNearbyVanishingStatement` asserts that two derived
stalks are zero. The first is the nearby stalk at \(y=0\) over the
strict target special point of the generic direct image. The second is
the nearby stalk of the original kernel at \(t=0\) over that point,
the \((\infty,\infty')\) pair. The first is constructed by pulling back
the arithmetic generic direct image to the geometric generic fibre
before applying \(i^*Rj_*\). There the target Kummer line is the
constant sheaf of its geometric stalk. The other factor is pulled
back from the \(y\)-line, so constant-family local acyclicity compares
its nearby stalk to its stalk at \(y=0\), which is zero by extension
by zero. Laumon's isolated-support lemma gives the source nearby stalk
as a direct summand of the target nearby stalk. The zero target special
restriction of the original kernel is the reason its vanishing cycles
are computed by nearby cycles in this calculation. [Laumon 1987,
(2.5.3.1)–(2.5.3.2), printed pp. 165–167](https://www.numdam.org/item/PMIHES_1987__65__131_0/),
SGA 4½, *Th. finitude*, Corollary 2.16, printed p. 243.

## External declarations

The following weil-conjectures declarations occur in the types or
values of this module, including inferred instances. All report
`propext`, `Classical.choice` and `Quot.sound` under `#print axioms`.
Both proposition declarations report the same three axioms.

- `AddCommGrpCat.monoidalCategory`
- `AddCommGrpCat.monoidalClosed`
- `AddCommGrpCat.monoidalPreadditive`
- `AddCommGrpCat.symmetricCategory`
- `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel`
- `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.generic`
- `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.i`
- `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.j`
- `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.mk`
- `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles`
- `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.total`
- `AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.ε`
- `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar`
- `AlgebraicGeometry.ProEtale.CondensedRing.lowerStar_additive`
- `AlgebraicGeometry.ProEtale.CondensedRing.openImmersionLowerShriek`
- `AlgebraicGeometry.ProEtale.CondensedRing.openImmersionLowerShriek_additive`
- `AlgebraicGeometry.ProEtale.CondensedRing.preservesFiniteColimits_openImmersionLowerShriek`
- `AlgebraicGeometry.ProEtale.CondensedRing.preservesFiniteLimits_openImmersionLowerShriek`
- `AlgebraicGeometry.ProEtale.CondensedRing.preservesKFlatQuasiIso_upperStar`
- `AlgebraicGeometry.ProEtale.CondensedRing.supportModules`
- `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_1`
- `AlgebraicGeometry.ProEtale.CondensedRing.supportModules._proof_2`
- `AlgebraicGeometry.ProEtale.CondensedRing.supportModules_grothendieck`
- `AlgebraicGeometry.ProEtale.CondensedRing.upperStar`
- `AlgebraicGeometry.ProEtale.CondensedRing.upperStar_additive`
- `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.ring._proof_1`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.ring._proof_2`
- `AlgebraicGeometry.ProEtale.QuotientChange.Modules`
- `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_1`
- `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_2`
- `AlgebraicGeometry.ProEtale.condensedArtinSchreierSheafOf`
- `AlgebraicGeometry.ProEtale.condensedRingObj`
- `AlgebraicGeometry.ProEtale.isCommMonObj_condensedRingObj`
- `AlgebraicGeometry.ProEtale.laxBraided_upperStarFromPoint`
- `AlgebraicGeometry.ProEtale.pointLowerStar._proof_1`
- `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorLeft_sheaf`
- `AlgebraicGeometry.ProEtale.preservesColimitsOfSize_tensorRight_sheaf`
- `AlgebraicGeometry.ProEtale.preservesFiniteColimits_tensorLeft_sheaf`
- `AlgebraicGeometry.ProEtale.sheafBraidedCategory`
- `AlgebraicGeometry.ProEtale.sheafMonoidalCategory`
- `AlgebraicGeometry.ProEtale.sheafMonoidalClosed`
- `AlgebraicGeometry.ProEtale.sheafSymmetricCategory`
- `AlgebraicGeometry.ProEtale.upperStarFromPoint`
- `AlgebraicGeometry.Scheme.isUnit_of_basicOpen_eq_top`
- `AlgebraicGeometry.affineLine`
- `CategoryTheory.Abelian.HasFunctorialFlatResolution`
- `CategoryTheory.Abelian.HasKInjectiveResolutions`
- `CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian`
- `CategoryTheory.Functor.PreservesKFlatQuasiIso`
- `CategoryTheory.Functor.leftDerivedFunctor`
- `CategoryTheory.Functor.rightDerivedFunctor`
- `CategoryTheory.GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall`
- `CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology`
- `CategoryTheory.GrothendieckTopology.isGrothendieckAbelian_sheaf_proEtTopology`
- `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall`
- `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_1`
- `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_2`
- `CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall`
- `CategoryTheory.Mod.braidedCategory`
- `CategoryTheory.Mod.instAbelian`
- `CategoryTheory.Mod.instHasColimitsOfShapeOfPreservesColimitsOfShapeTensorLeft_weilConjectures`
- `CategoryTheory.Mod.instIsGrothendieckAbelian_weilConjectures`
- `CategoryTheory.Mod.instMonoidalPreadditive_weilConjectures`
- `CategoryTheory.Mod.instPreadditive`
- `CategoryTheory.Mod.monoidalCategory`
- `CategoryTheory.Mod.monoidalClosed`
- `CategoryTheory.Sheaf.monObj_sheafCompose_obj`
- `CategoryTheory.Sheaf.monoidalPreadditive`
- `HasDerivedCategory.ofIsGrothendieckAbelian`
- `Profinite.isCommMonObj_padicAlgClRingObj`
- `Profinite.padicAlgClCondensedRing`
- `Profinite.padicAlgClRingObj`
- `Profinite.padicIntegersRingObj._proof_1`
- `Profinite.padicIntegersRingObj._proof_2`
- `SheafOfModules.RingedCoefficientProjection.cachedSheafifyModules`
- `SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules`
- `_private.WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedExactSequential`
- `_private.WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedModulePreadditive`
- `_private.WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorLeftSequential`
- `_private.WeilConjectures.AlgebraicGeometry.FiniteTypeAlgClHeartFiniteImage.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedTensorRightSequential`
- `_private.WeilConjectures.AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness.0.AlgebraicGeometry.Scheme.proEtaleSiteSmall`
- `_private.WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence.0.AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_four`
- `_private.WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence.0.AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_left`
- `_private.WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarPullbackSquareCoherence.0.AlgebraicGeometry.ProEtale.QuotientChange.module_tensor_right`
- `_private.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools.0.AlgebraicGeometry.ProEtale.CondensedRing.modulesFlat`
- `_private.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration.0.essentiallySmallSelfInstance`
- `_private.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar.0.AlgebraicGeometry.ProEtale.CondensedRing.cachedCoequalizers`
- `finiteProperCache11`
- `finiteProperCache9`
