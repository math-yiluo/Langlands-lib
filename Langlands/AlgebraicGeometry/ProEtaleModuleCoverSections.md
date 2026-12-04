# Sections of a pro-étale module over a weakly étale object

Let `Λ` be a commutative monoid object in condensed abelian groups (abelian sheaves on
`Profinite` for the coherent topology), and for a scheme `X` let `condensedRingObj Λ X` be the
corresponding ring object on the small pro-étale site `X.ProEt`. For a module `M` over it and a
weakly étale morphism `p : W ⟶ X`, an object `ProEt.mk p` of the site, this module identifies
maps from the regular module over `W` to the pullback `p^* M` (`CondensedRing.upperStar Λ p`)
with ordinary sections of the underlying abelian sheaf of `M` over `ProEt.mk p`. This is the
module form of the familiar fact that, for a sheaf `F` on a site and an object `U`, sections
`F(U)` are the global sections of the restriction of `F` to `U`.

## Declarations

- `moduleCoverSectionAddEquiv Λ p M` is an additive equivalence between
  `𝟙_ (Mod over W) ⟶ (CondensedRing.upperStar Λ p).obj M` and `M.X.obj.obj (op (ProEt.mk p))`.
  It is the composite of four identifications:
  1. a map out of the regular module is determined by its value on the unit
     (`Mod.regularHomAddEquiv`), a map `𝟙_ ⟶` the underlying sheaf of `p^* M`;
  2. the underlying sheaf of the module pullback is the pullback of the underlying abelian
     sheaf (`upperStarForgetIso`);
  3. maps out of the unit sheaf are global sections (`Sheaf.unitHomEvalAddEquiv`,
     `Sheaf.ΓNatIsoSheafSections` at the terminal object `ProEt.mk (𝟙 W)`);
  4. global sections of the pullback of an abelian sheaf `H` along `p` are the sections of `H`
     over `ProEt.mk p`: the germ along the diagonal lift `diagLift (ProEt.mk p)` is an
     isomorphism (`isIso_germ_diagLift` of the pinned package).
- `moduleCoverSection Λ p M s` is the section attached to `s`, and
  `bijective_moduleCoverSection` records that this assignment is bijective.
- `coverEndomorphism p a ha` is the endomorphism of the object `ProEt.mk p` of the site given by a
  morphism `a : W ⟶ W` with `a ≫ p = p`.
- `moduleCoverSection_restrict`: restricting the section of `s` along `coverEndomorphism p a ha`
  gives the section of `upperStarSectionMap Λ a ha M s`: the pullback of `s` along `a`, preceded
  by the unit isomorphism `𝟙_ ≅ a^* 𝟙_` and followed by the composition isomorphism
  `a^* p^* M ≅ (a ≫ p)^* M` and the transport along `a ≫ p = p`.
- `moduleCoverSection_regularEnd`: for global sections `c` of the coefficient ring on `X` and `d`
  on `W` whose actions agree under the identification of step 2 (hypothesis `hc`), the section of
  `s` precomposed with the regular endomorphism of `d` is the action of `c` on the section of `s`.

## Proofs

The comparison of step 4 with restriction is the naturality of germs along diagonals
(`map_comp_germ_diagLift` of the pinned package): restricting along an endomorphism `f` of
`ProEt.mk p` and taking the germ equals taking the germ and then applying the restriction map
`resOver` along `f.left`. On the other side, the global section of the underlying section of
`upperStarSectionMap Λ a ha M s` is computed from that of `s` by `resOver`: the pullback of
global sections is evaluated through the unit of the pullback–pushforward adjunction, which is
monoidal (`NatTrans.IsMonoidal.unit`), and the underlying section of a pulled-back map is
rearranged by the unit and composition isomorphisms of module pullback
(`moduleUnitSection_upperStar`, `forget_map_upperStarComp_inv_app`, `upperStarUnitHom_map_hom`).
Injectivity of the germ isomorphism then gives the restriction formula.

The scalar formula compares, through the same germ, the value on the unit of `d · s`
(`Mod.one_comp_regularLift_comp_hom`) with the action of `c`, using the naturality of germs in
the sheaf (`germ_naturality`).

## Implementation notes

The module removes three instances locally. The regular monoidal structure
`CategoryTheory.sfbRegularAbMonoidal` on abelian sheaves is not the monoidal structure over which
the condensed coefficient rings are monoid objects. The instances
`ModuleRingedComparison.internalPullMonoidal` and `internalPullOplax` give a different (equal up
to proof) monoidal structure on module pullback from the one, `CondensedRing.monoidal_upperStar`,
with which `upperStarSectionMap` is defined. The restriction formula is stated for the object
`ProEt.mk p` and its endomorphisms rather than for an arbitrary object of the site, so that the
pulled-back module and the restricted section live over the same scheme `W` syntactically.
