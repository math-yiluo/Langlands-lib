# Laumon's tame local Fourier transforms

This module states Laumon's computation of the local Fourier transforms
of tame representations, Laumon 1987 (2.5.3).

## The infinity blow-up chart

Let \(k\) be a finite field, \(E=\overline{\mathbf Q}_\ell\) with
\(\ell\ne\operatorname{char} k\), and \(\psi\) a nontrivial additive
character of \(k\). For the chart, take an integer \(n>0\), a primitive \(n\)-th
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

## The local transforms of tame representations

The second pair of statements describes Laumon's local Fourier
transforms \(\mathcal F^{(0,\infty')}\), \(\mathcal F^{(\infty,0')}\)
and \(\mathcal F^{(\infty,\infty')}\) of tame lisse inputs. The module
`Langlands.Correspondence.Laumon.LocalFourier` defines them as
`localFourierZeroInfinity`, `localFourierInfinityZero` and
`localFourierInfinityInfinity`. Each is the degree-one stalk at the
closed pair of the vanishing cycles of its local kernel over the target
end trait. Write \(K'\) for the target end field and
\(\Omega_s\) for its separable closure `endGenericClosure k`. The maps
`localFourierZeroInfinityAction`, `localFourierInfinityZeroAction` and
`localFourierInfinityInfinityAction` give the action of
\(\operatorname{Gal}(\Omega_s/K')\) on the stalks. They are defined from
a compatible system \(S\) of maps on the chosen vanishing cycles of the
product chart. The type `LocalFourierSystem k` selects maps satisfying
`VanishingCyclesMaps.IsSystem`, which makes them an arithmetic action
compatible with the vanishing-cycles triangle. Both statements hold for
every such \(S\). Each local kernel has zero stalk at the closed pair.
There the vanishing-cycles triangle identifies the vanishing stalk with
the nearby stalk, so compatibility with the triangle determines the
action on these stalks.

The input of \(\mathcal F^{(0,\infty')}\) lives on the punctured trait
at \(0\), and the inputs of the other two transforms live on the
punctured trait at \(\infty\). All punctured end traits are the
spectrum of the same field `endField k`, with the same uniformizer
`endUniformizer k`. The source end is recorded in the type of each
input, and the target end in the type of each comparison complex.

### Comparison modules

For a complex \(C\) on a punctured end trait \(\eta'\), `endGenericStalk`
is the degree-zero stalk cohomology at the closed point of the nearby
cycles of \(j_!C\) for the identity chart of the end trait. Here
\(j\) is the inclusion of \(\eta'\). `endGenericStalkAction` is the
action of \(\operatorname{Gal}(\Omega_s/K')\) on this module, induced by
the canonical action on nearby cycles `rationalNearbyStalkAction`. The
nearby cycles are \(\bar\imath^*R\bar\jmath_*\) of the restriction to the
geometric generic fibre [SGA 7 XIII (2.1.2.3), printed
p. 99]. For the identity chart that fibre is the point
\(\bar\eta=\operatorname{Spec}\Omega_s\). The module is therefore
\(\mathcal H^0(C_{\bar\eta})\) with its arithmetic action. For a lisse
sheaf in degree zero it is the Galois module of the sheaf.

`IsEquivariantlyIsomorphic ρ ρ'` asserts an isomorphism of modules
that intertwines the two families of maps.

The comparison complexes use the following objects.

- `endUniformizerToGm k e` is the map from the punctured end trait to
  \(\mathbf G_m\) that sends the coordinate to the uniformizer \(t\).
- `kummerLisseSheaf` is the Kummer line `kummerLine` on \(\mathbf G_m\)
  (Laumon, Remarque (1.1.3.7)) as a lisse sheaf. `endKummerSheaf k ℓ n
  hζ₀ e χ` is its pullback \(\mathcal K_\chi(t)\) along
  `endUniformizerToGm k e`. This is Laumon's \(V_\chi=\pi^*\mathcal
  K_\chi\), where \(\pi\colon\eta\to\mathbf G_m\) pulls the
  coordinate back to the uniformizer.
- `gaussLine k ℓ n hζ₀ χ ψ` is the compactly supported pushforward of
  \(\mathcal K_\chi\otimes\mathcal L_\psi\) to \(\operatorname{Spec}k\),
  shifted by \([1]\). For the nontrivial characters of the statement
  its geometric fibre is a line in degree zero, namely
  \(H^1_c(\mathbf G_m\otimes\bar k,\mathcal K_\chi\otimes\mathcal
  L_\psi)\), Laumon's \(G(\chi,\psi)\) of (1.4.3.2), with its
  geometric Frobenius. `endKummerGaussComplex k ℓ n hζ₀ e χ χ' ψ` is
  \(\mathcal K_\chi(t')\otimes G(\chi',\psi)\) on \(\eta'_e\), with the
  Gauss line pulled back along `puncturedEndToBase k e`. Target inertia
  acts trivially on the Gauss factor, giving Laumon's unramified
  \(G\)-module structure on \(G(\chi',\psi)\).
- `ProEtale.tateTwistDerived (puncturedEnd k .dualZero) ℓ (-1)` is the
  Tate twist \(E(-1)\) in degree zero, the dual of
  \(E(1)=E\otimes\varprojlim\mu_{\ell^m}\). Geometric Frobenius acts on
  it by \(\#k\). This is Laumon's normalization of
  \(\overline{\mathbf Q}_\ell(-1)\).

### Characters

`LocalFourierTameCharacterStatement` is Laumon's Proposition
(2.5.3.1). Let \(\psi\ne 1\).

1. For the trivial input \(E\), the transform
   \(\mathcal F^{(0,\infty')}(E)\) is equivariantly isomorphic to the
   constant line \(E\) on \(\eta'_{\infty'}\). The transform
   \(\mathcal F^{(\infty,0')}(E)\) is equivariantly isomorphic to
   \(E(-1)\) on \(\eta'_{0'}\), and \(\mathcal F^{(\infty,\infty')}(E)=0\).
2. Take \(n>0\), a primitive \(n\)-th root of unity in \(k\) and a
   nontrivial character \(\chi\) of \(\mathbf Z/n\). Then
   \[
   \mathcal F^{(0,\infty')}(\mathcal K_\chi(t))\simeq
     \mathcal K_\chi(t')\otimes G(\chi,\psi),\qquad
   \mathcal F^{(\infty,0')}(\mathcal K_\chi(t))\simeq
     \mathcal K_\chi(t')\otimes G(\chi^{-1},\psi),
   \]
   equivariantly, on \(\eta'_{\infty'}\) and \(\eta'_{0'}\)
   respectively, and \(\mathcal F^{(\infty,\infty')}(\mathcal
   K_\chi(t))=0\).

In Laumon's coordinates the source and target uniformizers are
\(x\) and \(1/x'\) for \((0,\infty')\), and \(1/x\) and \(x'\) for
\((\infty,0')\). The formulas come from the global formula
\(\mathcal F_\psi(j_!\mathcal K_\chi[1])\simeq j'_!\mathcal
K_{\chi^{-1}}[1]\otimes G(\chi,\psi)\) of (1.4.3.2)(iii), through the
local–global comparison (2.4.2.1). At \((\infty,0')\) the input
\(\mathcal K_\chi(1/x)=\mathcal K_{\chi^{-1}}(x)\) gives the factor
\(G(\chi^{-1},\psi)\). The trivial input uses the constant and punctual
formulas of (1.2.3.1). The vanishing of \(\mathcal
F^{(\infty,\infty')}\) for the nontrivial character is the infinity
chart calculation above. [Laumon 1987, (2.5.3.1) and its proof, printed
pp. 165–167](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

### Tame representations

A lisse sheaf \(V\) on a punctured end trait is tame (`IsTameEndLisse`)
when the wild inertia `endWildInertia k` acts trivially on its geometric
stalk under `fieldMonodromy`. That subgroup fixes the tame closure of
the end field, generated by the constants and the roots of the
uniformizer of order prime to the characteristic.

`LocalFourierTameVanishingStatement` gives the following conclusions for
\(\psi\ne 1\) and every tame \(V\).

- \(\mathcal F^{(0,\infty')}(V)\) (for \(V\) at \(0\)) and
  \(\mathcal F^{(\infty,0')}(V)\) (for \(V\) at \(\infty\)) are finite
  modules over the global sections of the coefficient ring
  \(\overline{\mathbf Q}_\ell\). Their rank equals the dimension of the
  geometric stalk of \(V\) over `PadicAlgCl ℓ`. Every element of
  `endWildInertia k` acts on them by the identity, so they are tame.
- \(\mathcal F^{(\infty,\infty')}(V)=0\) for \(V\) at \(\infty\).

These are the tame cases of Théorème (2.4.3)(i) b), (ii) b) and (iii) b).
The input has Swan conductor zero and slope support contained in
\(\{0\}\). Laumon proves the assertions for tame \(V\) in
(2.5.3) from (2.5.3.1), after reduction to an algebraically closed
residue field by (2.5.2) and to simple modules by (2.5.1).
[Laumon 1987, Théorème (2.4.3), printed pp. 163–164, and (2.5.3),
printed p. 165](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## External declarations

The following weil-conjectures declarations occur in the types or
values of this module, including inferred instances. Under
`#print axioms`, `CategoryTheory.MonObj.Γ` depends on no axioms and
every other one reports `propext`, `Classical.choice` and
`Quot.sound`. The four proposition declarations report the same three
axioms.

- `AddCommGrpCat.monoidalCategory`
- `AddCommGrpCat.monoidalClosed`
- `AddCommGrpCat.monoidalPreadditive`
- `AddCommGrpCat.symmetricCategory`
- `AlgebraicGeometry.ProEtale.AdicSheaf`
- `AlgebraicGeometry.ProEtale.AdicSheaf._proof_1`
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
- `AlgebraicGeometry.ProEtale.IsAdicLisseSheaf`
- `AlgebraicGeometry.ProEtale.LisseMonodromy.StalkSpace`
- `AlgebraicGeometry.ProEtale.LisseSheaf`
- `AlgebraicGeometry.ProEtale.LisseSheaf.unit`
- `AlgebraicGeometry.ProEtale.LisseSheaf.upperStar`
- `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.ring._proof_1`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.ring._proof_2`
- `AlgebraicGeometry.ProEtale.QuotientChange.Modules`
- `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_1`
- `AlgebraicGeometry.ProEtale.QuotientChange.Modules._proof_2`
- `AlgebraicGeometry.ProEtale.adicConstantSheaf`
- `AlgebraicGeometry.ProEtale.adicConstantSheaf.monObj`
- `AlgebraicGeometry.ProEtale.adicLisseSheaf`
- `AlgebraicGeometry.ProEtale.adicSheafEquivCondensedMod`
- `AlgebraicGeometry.ProEtale.boundedConstructible`
- `AlgebraicGeometry.ProEtale.boundedConstructible._proof_1`
- `AlgebraicGeometry.ProEtale.boundedConstructible._proof_2`
- `AlgebraicGeometry.ProEtale.boundedConstructible._proof_3`
- `AlgebraicGeometry.ProEtale.boundedConstructible._proof_5`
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
- `AlgebraicGeometry.ProEtale.tateTwistDerived`
- `AlgebraicGeometry.ProEtale.upperStarFromPoint`
- `AlgebraicGeometry.Scheme.isUnit_of_basicOpen_eq_top`
- `AlgebraicGeometry.WeilCoefficients`
- `AlgebraicGeometry.affineLine`
- `CategoryTheory.Abelian.HasFunctorialFlatResolution`
- `CategoryTheory.Abelian.HasKInjectiveResolutions`
- `CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian`
- `CategoryTheory.Functor.PreservesKFlatQuasiIso`
- `CategoryTheory.Functor.leftDerivedFunctor`
- `CategoryTheory.Functor.rightDerivedFunctor`
- `CategoryTheory.GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall`
- `CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall`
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
- `CategoryTheory.MonObj.Γ`
- `CategoryTheory.MonObj.Γ.instCommRing`
- `CategoryTheory.MonObj.Γ.instRing`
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
