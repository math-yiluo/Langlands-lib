# The local Fourier inverse and its slope range

The module states the two `LocalFourierInverse` rows of
[the local Fourier design](../../../notes/henniart/laumon-local-fourier-weil-conjectures-design.md),
§4.6: Laumon's Théorème (2.4.3)(i) b)–c) and (ii) b) for \(\mathcal F^{(0,\infty')}\).
Fix a finite field \(k\) of size \(q\), a prime \(\ell\) different from its
characteristic and a nontrivial \(\overline{\mathbf Q}_\ell^\times\)-valued
additive character \(\psi\) of \(k\). Write \(F\) for
\(\mathcal F_\psi^{(0,\infty')}\) and \(G\) for the exchanged transform
\(\mathcal F_\psi^{(\infty',0)}\), from the dual infinity to the origin. Exchanging
the two lines keeps the Fourier pairing \(xx'\), so \(G\) is the phase
`.infinityZero` of `localFourierStalk` (Laumon's \(\mathcal F^{(\infty,0')}\)) with
the roles of the lines exchanged.
[Laumon 1987, (2.4.2.3) and (2.4.3), pp. 163–164](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

| Design row | Lean statements |
| --- | --- |
| first `LocalFourierInverse` row | `LocalFourierLeftCompositionStatement`, `LocalFourierExchangedCompositionStatement` |
| second `LocalFourierInverse` row | `LocalFourierSlopeLessThanOneStatement`, `LocalFourierEquivalenceStatement` |

Every statement quantifies over the finite field, the prime, the nontrivial character and
every compatible system `S : LocalFourierSystem k` of maps on the chosen vanishing
cycles. The forward kernel is extended by zero from the punctured target, so its
restriction to the target special fibre vanishes. The exchanged kernel is extended
by zero from the punctured source, so its special-fibre term has zero stalk at the
pair of closed points. In both phases the nearby-to-vanishing map is an isomorphism at
that stalk. Compatibility with the triangle determines the action and morphism maps
there from the corresponding nearby-cycle maps, independently of `S`.

## Lisse categories and lifts

All punctured ends are the spectrum of the same field `endField k`, the henselian
presentation of the module `Traits`. `LocalFourierEndLisse k ℓ e` is the category of
arithmetic lisse sheaves on the punctured end `e`; the label only records which end,
and so which coordinate of the Fourier kernels, is meant. The field monodromy comparison
of the module `FieldMonodromy` identifies these categories with continuous finite-model
representations of the arithmetic Galois group.

`endLisseSlopesLessThanOne` is the full subcategory at the dual infinity whose slopes
`localFourierInputSlopes` (the slopes after restriction along `completionRestriction`,
as in the module `LocalFourierSlopeVanishing`) all lie in \((-\infty,1)\);
`LocalFourierSlopeLisse` is this full subcategory as a category.

`IsLocalFourierLisseLift ψ φ S I F` says that a functor `F` to lisse sheaves realizes
the phase `φ` on the inputs `I`: there are linear isomorphisms from the monodromy of
`F X` onto the raw stalks `localFourierStalk` of `I X` (with scalars restricted by
`localFourierStalkScalars`) that intertwine the arithmetic actions
`localFourierStalkAction` of `S` (`IsLocalFourierStalkIdentification`) and are natural
for the stalk maps `localFourierStalkMap` of `S`. The input complex maps are given by
`localFourierLisseInputMap`, which places the underlying condensed module morphism in
degree zero, matching `localFourierInput`. A lift exists only when the stalks are finite,
continuous and defined over a finite extension. This is part of each conclusion. With
the object values and the linear stalk identifications fixed, naturality determines the
stalk map of each lifted morphism. Faithfulness of field monodromy then determines the
morphism from its stalk map.

## Reflection and Tate twist

The coordinate reflections \(a\) at the origin and \(a'\) at the dual infinity are
the restrictions of \(x\mapsto -x\) and \(x'\mapsto -x'\). They send the
uniformizers \(t=x\) and \(t'=1/x'\) to \(-t\) and \(-t'\), so on the common
presentation both are the automorphism \(t\mapsto -t\) of `endField k`. The module
constructs it as follows.

- `comap_eval₂RingHom_endConstantHom_maximalIdeal`: for \(z\) in the maximal ideal,
  the map \(k[x]\to\) `endRing k`, \(x\mapsto z\), pulls the maximal ideal back to
  \((x)\), since an element of `endRing k` is a unit exactly when its residue is
  nonzero.
- `existsUnique_endRingReflection`: there is exactly one local endomorphism of
  `endRing k` fixing the constants and sending \(t\) to \(-t\), by the universal
  property `existsUnique_endRing_hom` of the end ring as the henselization of \(k[x]\)
  at \(x=0\), applied to \(x\mapsto -t\). `endRingReflection` is this endomorphism;
  `endRingReflection_spec`, `endRingReflection_endConstantHom` and
  `endRingReflection_endUniformizer` record its defining properties.
- `endRingReflection_comp_self`: its square fixes the constants and \(t\), so it is the
  identity by the same uniqueness for \(x\mapsto t\).
- `endRingReflectionEquiv` is the resulting involution, `endFieldReflection` its
  extension to the fraction field (`isFractionRing_endRing`), and
  `puncturedEndReflection k e` its spectrum, the reflection of the punctured end `e`.

At the origin this is the map induced on the henselization at \(x=0\) by the global
negation `affineLine.neg` of `weil-conjectures`, which Fourier inversion uses. The local
map is a new auxiliary construction on the end traits, not a second version of the global
one; the module states no comparison between the two.

`localFourierEndTateLine` is the arithmetic Tate line
\(\overline{\mathbf Q}_\ell(1)\) on the punctured end, `ProEtale.tateTwist` with
exponent \(1\); it is lisse by `isLocallyFree_tateTwist` applied to the structure map
`puncturedEndToBase` to \(\operatorname{Spec} k\), where \(\ell\) is invertible.
Geometric Frobenius acts on it by \(q^{-1}\).
`localFourierReflectionTateFunctor ℓ e` is the correction \(W\mapsto a^*W(1)\): lisse
pullback along `puncturedEndReflection k e` followed by `fieldLisseTensor` with the Tate
line. Laumon's global transform uses the kernel \(\mathcal L_\psi(xx')\) and the shift
\([1]\) on each application, and its same-character double transform is reflected
pullback twisted by \((-1)\); hence the local correction uses \((1)\).
[Laumon 1987, (1.2.2.3), p. 143, and (2.5.6), p. 169](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Composition isomorphisms

`LocalFourierLeftCompositionStatement`: \(F\) and \(G\) have lisse lifts on all
inputs, and \(a^*G(F(V))(1)\cong V\) naturally in every input \(V\) at the origin.
In (2.5.6) the Fourier transform of the zero extension of the canonical extension of
\(V\), tame at infinity, has monodromy \(F(V)\) at the dual infinity by stationary
phase and the tame vanishing of \(\mathcal F^{(\infty,\infty')}\). The finite-origin
cycle comparison applied to the reflected double transform identifies its origin
vanishing cycles with \(G(F(V))\), and global inversion identifies them with
\(a^*V(-1)\).
[Laumon 1987, (2.5.6), p. 169, with (1.2.2.3), (2.3.2.1), (2.3.3.1), (2.4.2.1), (2.5.3)–(2.5.4)](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

`LocalFourierExchangedCompositionStatement`: \(F\) has a lisse lift on all inputs,
\(G\) has one on the inputs at the dual infinity with all slopes \(<1\), and
\(a'^*F(G(W))(1)\cong W\) naturally in such \(W\). Extend \(W\) canonically to
the punctured dual line with tame monodromy at \(0'\), and extend by zero. The first
global transform has finite-origin vanishing cycles \(G(W)\) and tame monodromy at
infinity, by the finite-origin comparison and the slope vanishing at infinity. In the
second transform the tame infinity phase vanishes, the finite-origin phase is
\(F(G(W))\), and the reflected double transform identifies it with \(a'^*W(-1)\).
Both isomorphisms are of arithmetic representations over \(k\), since the lifts
intertwine the arithmetic actions.
[Laumon 1987, (2.5.3)–(2.5.6), pp. 165–169](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Slope bound and equivalence

`LocalFourierSlopeLessThanOneStatement`: for every input \(V\) at the origin, the
stalk \(F(V)\) is equivariantly the monodromy of a lisse sheaf at the dual infinity
with all slopes \(<1\). To obtain it, split \(W=F(V)=W_{<1}\oplus W_{\ge 1}\). The
reverse transform kills \(W_{\ge 1}\) by (2.5.4) (`LocalFourierInfinityZeroVanishingStatement`
in the module `LocalFourierSlopeVanishing`). With \(Y=G(W_{<1})\) the left composition
identifies \(V\) with \(a^*Y(1)\), and the exchanged composition identifies
\(W_{<1}\) with \(a'^*F(Y)(1)\). The rank formula of (2.5.5) for \(V\) and \(Y\)
and invariance of rank and Swan conductor under reflection and Tate twist give
\(\dim W=\dim W_{<1}\), so \(W_{\ge 1}=0\).
[Laumon 1987, (2.4.3)(i) b), p. 163, and (2.5.4)–(2.5.6), pp. 167–169](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

`LocalFourierEquivalenceStatement`: there is an equivalence `e` from the inputs at the
origin onto `LocalFourierSlopeLisse` whose functor, followed by the inclusion, lifts
\(F\); its inverse is naturally isomorphic to \(W\mapsto a^*G(W)(1)\) for a lift
\(G\) of the exchanged transform on these inputs; and `e` preserves and reflects
irreducibility of the arithmetic monodromy. Commutation of the transform with
simultaneous coordinate reflection and with the Tate line from the base puts both
compositions in terms of the same quasi-inverse. The slope projectors are exact, so the
slope-\(<1\) subcategory is closed under subquotients and its simple objects are the
lisse sheaves with irreducible monodromy. The statement is phrased through the
unbundled stalks of the module `LocalFourier` and their lisse lifts.
[Laumon 1987, (2.4.3)(i) c) and (ii) b), p. 163, and (2.5.6), p. 169](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
[Companion source map, §3](../../../notes/henniart/laumon-local-fourier-source-map.md)

## External declarations

The following direct dependencies from `weil-conjectures`
(`a25955cde4f85f67bef3149a6efc3efe20c22132`) occur in the elaborated types and
values. Each reports `propext`, `Classical.choice` and `Quot.sound` under
`#print axioms`, except `CategoryTheory.MonObj.Γ`, which reports no axioms.

- `AddCommGrpCat.monoidalCategory`
- `AddCommGrpCat.monoidalClosed`
- `AddCommGrpCat.monoidalPreadditive`
- `AddCommGrpCat.symmetricCategory`
- `AlgebraicGeometry.ProEtale.AdicSheaf`
- `AlgebraicGeometry.ProEtale.AdicSheaf._proof_1`
- `AlgebraicGeometry.ProEtale.CondensedRing.neZero_natCast_of_ringChar_ne`
- `AlgebraicGeometry.ProEtale.CondensedRing.supportModules_grothendieck`
- `AlgebraicGeometry.ProEtale.EtaleChartComparison.proMonoidalClosed`
- `AlgebraicGeometry.ProEtale.EtaleChartComparison.proWeakSheafify`
- `AlgebraicGeometry.ProEtale.IsAdicLisseSheaf`
- `AlgebraicGeometry.ProEtale.LisseMonodromy.StalkSpace`
- `AlgebraicGeometry.ProEtale.LisseSheaf`
- `AlgebraicGeometry.ProEtale.LisseSheaf.upperStar`
- `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.ring._proof_1`
- `AlgebraicGeometry.ProEtale.ModuleRingedComparison.ring._proof_2`
- `AlgebraicGeometry.ProEtale.adicConstantSheaf`
- `AlgebraicGeometry.ProEtale.adicConstantSheaf.isCommMonObj`
- `AlgebraicGeometry.ProEtale.adicConstantSheaf.monObj`
- `AlgebraicGeometry.ProEtale.adicLisseSheaf`
- `AlgebraicGeometry.ProEtale.adicSheafEquivCondensedMod`
- `AlgebraicGeometry.ProEtale.adicUpperStar`
- `AlgebraicGeometry.ProEtale.condensedRingObj`
- `AlgebraicGeometry.ProEtale.isLocallyFree_tateTwist`
- `AlgebraicGeometry.ProEtale.laxBraided_upperStarFromPoint`
- `AlgebraicGeometry.ProEtale.pointLowerStar._proof_1`
- `AlgebraicGeometry.ProEtale.preservesFiniteColimits_tensorLeft_sheaf`
- `AlgebraicGeometry.ProEtale.sheafBraidedCategory`
- `AlgebraicGeometry.ProEtale.sheafMonoidalCategory`
- `AlgebraicGeometry.ProEtale.tateTwist`
- `AlgebraicGeometry.ProEtale.upperStarFromPoint`
- `AlgebraicGeometry.WeilCoefficients`
- `CategoryTheory.GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall`
- `CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology`
- `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall`
- `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_1`
- `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_2`
- `CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall`
- `CategoryTheory.Mod.instAbelian`
- `CategoryTheory.Mod.tensorLeft`
- `CategoryTheory.MonObj.Γ`
- `CategoryTheory.MonObj.Γ.instRing`
- `CategoryTheory.Sheaf.monObj_sheafCompose_obj`
- `CategoryTheory.Sheaf.monoidalPreadditive`
- `HasDerivedCategory.ofIsGrothendieckAbelian`
- `IsRegularLocalRing.isDomain`
- `Profinite.padicAlgClCondensedRing`
- `Profinite.padicAlgClRingObj`
- `Profinite.padicIntegersRingObj._proof_1`
- `Profinite.padicIntegersRingObj._proof_2`
- `SheafOfModules.RingedCoefficientProjection.cachedSheafifyModules`
- `SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules`
- `_private.WeilConjectures.AlgebraicGeometry.ProperBaseChange.CechPerfectModelCompleteness.0.AlgebraicGeometry.Scheme.proEtaleSiteSmall`
- `_private.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration.0.essentiallySmallSelfInstance`
