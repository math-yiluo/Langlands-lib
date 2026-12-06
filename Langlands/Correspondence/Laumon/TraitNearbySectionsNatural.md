# Naturality of the nearby stalk as morphisms on the geometric generic fibre

Module `Langlands.Correspondence.Laumon.TraitNearbySectionsNatural`. It imports
`TraitNearbySectionsHom`, which defines the maps `genericToNearbyHom` and `genericToNearbyStalkHom`
on a chart `f : X ⟶ Spec A` over `ι : A →+* endStrictRing k` and imports `SchemeSectionsHom`,
where the restriction `schemeSectionsRestrict` and the adjoint steps `schemeSectionsLift` and
`schemeSectionsCounit` along a morphism of schemes `j : Y' ⟶ Y` are defined.

## Mathematical content

For a complex `B` on `X`, write `B^nr` for its pullback to the chart `X^nr` (`strictChartPullback`)
and `ε`, `j`, `i` for the maps of the nearby-cycles model `traitNearbyModel ι f`: the
identification `ε` of the geometric generic fibre with the base change of `X^nr`, the inclusion `j`
of the geometric generic fibre into the total space and the inclusion `i` of the special fibre. A
morphism `w : Lπ^*(Λ[-n]) ⟶ Lε^* B^nr` on the geometric generic fibre gives, by adjunction along
`j` and restriction along `i`, a morphism `genericToNearbyHom Λ f B n w` into the nearby cycles
`Ψ(B^nr) = Li^* Rj_* Lε^* B^nr`, and restricting it to a point `x` of the special fibre gives
`genericToNearbyStalkHom Λ f B x n w`, written with morphisms out of the unit complex. For the
identity chart of the henselian trait over a finite field and its geometric special point, it is
the bijection of SGA 7 XIII (2.1.4) between sections on the geometric generic fibre and the stalk
of the nearby cycles (`bijective_genericToNearbyStalkHom`); for a general chart it is the
restriction to one stalk. The module proves that both maps are natural in `B`: they are built from
adjunction units and counits and from restriction, each of which commutes with composition by a
morphism of complexes.

## Declarations

- `schemeSectionsCounit_comp`: for `v : Lπ^*(Λ[-n]) ⟶ Rj_* P` and `g : P ⟶ P'`,
  `schemeSectionsCounit Λ j n (v ≫ Rj_* g) = schemeSectionsCounit Λ j n v ≫ g`. The proof unfolds
  `schemeSectionsCounit` (restriction along `j` followed by the counit of
  `derivedUpperStarLowerStarAdjunction Λ j`) and uses `schemeSectionsRestrict_comp` and the
  naturality of the counit.
- `schemeSectionsLift_comp`: for `w : Lπ^*(Λ[-n]) ⟶ P` and `g : P ⟶ P'`,
  `schemeSectionsLift Λ j n (w ≫ g) = schemeSectionsLift Λ j n w ≫ Rj_* g`. Both sides have the
  same image under the injective map `schemeSectionsCounit` (`schemeSectionsCounit_injective`), by
  `schemeSectionsCounit_lift` and `schemeSectionsCounit_comp`.
- `genericToNearbyHom_comp_eq`: `genericToNearbyHom` applied to `w ≫ Lε^* (g^nr)` equals the
  composite of `schemeSectionsRestrict` along `i` of `schemeSectionsLift` along `j` of `w` with
  `Li^* Rj_* Lε^* (g^nr)`, by the two lemmas above and `schemeSectionsRestrict_comp`.
- `genericToNearbyHom_natural`: for `g : B ⟶ B'`,
  `genericToNearbyHom Λ f B' n (w ≫ Lε^* (g^nr)) = genericToNearbyHom Λ f B n w ≫ Ψ(g^nr)`, where
  `Ψ(g^nr)` is `((traitNearbyModel ι f).nearbyCycles Λ).map` of `g^nr`. The right-hand side of
  `genericToNearbyHom_comp_eq` is this composite by definition.
- `genericToNearbyStalkHom_natural`: the same identity after restriction to a point
  `x : Spec F ⟶ strictChartSpecial ι f`, with `Lx^* Ψ(g^nr)` on the right. The proof unfolds
  `genericToNearbyStalkHom` and uses `genericToNearbyHom_natural` and `schemeSectionsRestrict_comp`.

## References

- P. Deligne, *Le formalisme des cycles évanescents*, in *Groupes de monodromie en géométrie
  algébrique (SGA 7 II)*, LNM 340 (1973), Exposé XIII, (2.1.1)–(2.1.4), printed pp. 98–100.
