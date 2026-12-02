# Restriction of scalars and derived pro-étale pushforward

For any morphism `f : X ⟶ Y` of schemes and any map `a : Λ ⟶ Λ'` of
commutative condensed coefficient rings, `derivedLowerStarRestrictionIso`
identifies `Rf_*^{Λ'} ⋙ D(Res_Y)` with `D(Res_X) ⋙ Rf_*^Λ`. The functor
`D(Res)` applies restriction of scalars in each degree. The isomorphism
uses the conjugate of `derivedUpperStarExtendScalarsIso` along the
composite adjunctions built from `Lf^* ⊣ Rf_*` and `L(Ext) ⊣ D(Res)`.
This construction applies to nonflat coefficient changes.

The unit identity `upperStar_map_unit_comp_derivedComapLeftDerivedUpperStarIso_hom_app`
identifies the mate of the pullback comparison along `L(Ext) ⊣ D(Res)`
with the levelwise commutation of pullback and restriction of scalars.
The double mate formula then expresses the direct-image isomorphism
as the mate of that commutation along `Lf^* ⊣ Rf_*`.

`derivedLowerStarRestrictionIso_hom_app_Qh` compares the derived and
underived direct-image maps using the units of the right derived
functors. Its proof applies `Adjunction.map_app_mateEquiv_app` and the
derived unit and counit identities. The generic lemma
`Langlands.DerivedCone.rightDerivedRestriction_eq` uses the universal
property of right derivation to identify any comparison satisfying that
unit equation with `Functor.rightDerivedPullback` after the exact
functor comparison on the target. Its application here gives
`derivedLowerStarRestrictionIso_hom_app_Q`, the corresponding formula on
cochain complexes.

If `I` is a K-injective complex over `Λ'`, the computation unit for `Rf_*^Λ`
on the degreewise restriction of `I` is an isomorphism
(`isIso_lowerStar_rightDerivedFunctorUnitQ_comap`). The formula on
complexes proves this by cancellation from the computation isomorphism
for `I` and the derived and underived restriction comparisons.
