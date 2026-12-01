# The local Galois module of an étale sheaf is a restriction of the generic one

The module `Langlands.Correspondence.Laumon.TorsionBoundaryRestriction` compares, for an étale
sheaf `F` of `Λ`-modules on a nonempty open `U` of an integral scheme `C` (`Λ : Type (u + 1)` a
field), two Galois modules defined in `Langlands.Correspondence.Laumon.EulerPoincare` and
`Langlands.Correspondence.Laumon.LisseTorsionModelInputs`:

- the local Galois module `torsionBoundaryModule Λ F Q` at an ideal `Q` of the integral closure
  of `Γ(C, W)` in `K(C)^sep`: the fibre of the pullback of `F` along the punctured henselian
  neighbourhood `henselianPoint C U W Q : Spec K_Q → U` at the Galois point
  `Spec K(C)^sep → Spec K_Q`, an `AddCommGrpCat`-valued action of `Gal(K(C)^sep/K_Q)`, with
  `K_Q = placeDecompositionField C W Q`;
- the generic Galois module `torsionGenericMonodromy Λ U F`: the fibre of the pullback of `F`
  along the generic point `curveGenericPoint C U : Spec K(C) → U` at the Galois point
  `Spec K(C)^sep → Spec K(C)`, a `Λ`-linear representation of `Gal(K(C)^sep/K(C))`.

The main result is that the first is the second restricted along
`AlgEquiv.restrictScalars K(C) : Gal(K(C)^sep/K_Q) → Gal(K(C)^sep/K(C))`:

- `torsionBoundaryModuleAddEquiv Λ F Q : (torsionBoundaryModule Λ F Q).V ≃+
  torsionGenericMonodromy Λ U F`, and
- `torsionBoundaryModuleAddEquiv_ρ`: for `σ ∈ Gal(K(C)^sep/K_Q)` and `m`,
  `e (σ · m) = (torsionGenericMonodromy Λ U F).ρ (AlgEquiv.restrictScalars K(C) σ) (e m)`.

Geometrically, both modules are the fibre of `F` at the geometric point `Spec K(C)^sep → U`,
since `Spec K_Q → U` factors as `Spec K_Q → Spec K(C) → U`
(`specAlgebraMap_comp_curveGenericPoint`, true by definition of `henselianPoint`), and the
Galois actions are both induced by the action of `Spec σ` on this geometric point.

## Galois points of a field over a scheme

Section `FieldPoint`: `k`, `Ω` fields of universe `u`, `Ω` separably closed over `k`,
`f : Spec k → X`. The Galois point `Scheme.galoisPoint k Ω` and its action
`Scheme.galoisPointAct k Ω` of `Gal(Ω/k)` are those of weil-conjectures
(`WeilConjectures.AlgebraicGeometry`); `fiberAct` is the action on fibres of
`Langlands.Sheaf.PointActionModules`.

- `galoisFiberUpperStarIsoOfCompEq Λ f s hs G`: for `s = (Spec Ω → Spec k → X)`, the fibre at the
  Galois point of `f^* G` is isomorphic to the fibre of `G` at the point `s` of the small étale
  site (`Scheme.pointSmallEtale s`), both as fibres of presheaves of `Λ`-modules. It is the
  composite of `GrothendieckTopology.Point.uliftSheafFiberIso` (the Galois point is the
  universe-lifted point `Scheme.pointSmallEtale (Spec Ω → Spec k)`), weil-conjectures's
  `Etale.upperStarCompSheafFiberIso` (fibres of a pullback) and `eqToIso` along `hs`.
- `toPresheafFiber_galoisFiberUpperStarIsoOfCompEq_inv`: the inverse sends the germ of a section
  `a ∈ G(V)` at a point `v` of `V` over `Spec Ω → X` to the germ of the pulled-back section
  (the unit of `Etale.upperStarLowerStarAdjunction`) at the point `(v, Spec Ω → Spec k)` of
  `V ×_X Spec k` (`Scheme.pointSmallEtaleFiberEtaleIso`). Proof: rewrite with
  weil-conjectures's `Etale.toPresheafFiber_upperStarCompSheafFiberIso_inv` and
  `GrothendieckTopology.Point.toPresheafFiber_uliftSheafFiberIso_hom_app`.
- `galoisOverHom_comp_pointSmallEtaleFiberEtaleIso_inv`: precomposing the point
  `(v, Spec Ω → Spec k)` with `Spec σ` (`Scheme.galoisOverHom σ`) gives the point attached to
  the image of `v` under `Scheme.pointSmallEtaleHom` for `Spec σ`. Proof: compare both
  projections out of the fibre product (`pullback.hom_ext`).
- `toPresheafFiber_hom_presheafFiber_app`: a morphism of points `φ : Φ₁ ⟶ Φ₂` acts on fibres
  by sending the germ at `(V, v)` to the germ at `(V, φ v)`
  (`GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc`).
- `galoisFiberUpperStarIsoOfCompEq_inv_fiberAct` (equivariance): under `galoisFiberUpperStarIsoOfCompEq`, the
  action of `σ ∈ Gal(Ω/k)` on the Galois fibre is the endomorphism of the fibre at `s` induced by
  `Scheme.pointSmallEtaleHom s σ`. Proof: both sides are maps out of a fibre, so they agree if
  they agree on germs (`GrothendieckTopology.Point.presheafFiber_hom_ext`); evaluate both on a
  germ with the three previous results and `toPresheafFiber_fiberAct`.
- `pointSmallEtaleHom_congr`: `Scheme.pointSmallEtaleHom s φ hφ` depends only on `φ`.

## Forgetting the module structure

Section `Forget`: `presheafFiberForgetAddEquiv Λ Φ P` identifies the fibre of the presheaf of
abelian groups underlying a presheaf `P` of `Λ`-modules with the abelian group underlying the
fibre of `P` (`GrothendieckTopology.Point.presheafFiberCompIso` for the forgetful functor), and
`presheafFiberForgetAddEquiv_presheafFiberAct` shows that it commutes with the action of a group
acting on the point. Proof: check on germs, using
`GrothendieckTopology.Point.toPresheafFiber_presheafFiberAct` and
`GrothendieckTopology.Point.toPresheafFiber_presheafFiberCompIso_hom_app`.

## Two fields with the same separable closure

Section `FieldRestriction`: fields `K ⊆ L ⊆ Ω`, `Ω` separably closed, `g : Spec K → X` and
`h : Spec L → X` with `h = (Spec L → Spec K → X)`.

- `specAlgebraMap_comp_specAlgebraMap`, `specMap_comp_specAlgebraMap` and
  `specAlgebraMap_comp_eq`: the geometric points `Spec Ω → Spec L → X` and
  `Spec Ω → Spec K → X` agree, and `Spec τ` fixes `Spec Ω → Spec K` for `τ ∈ Gal(Ω/K)`.
- `galoisFiberRestrictionIso` and its linear form `galoisFiberRestrictionLinearEquiv`: the
  Galois fibre of `h^* G` over `L` is the Galois fibre of `g^* G` over `K`, both being
  identified with the fibre of `G` at `Spec Ω → X` by `galoisFiberUpperStarIsoOfCompEq`.
- `galoisFiberRestrictionIso_hom_fiberAct`, `galoisFiberRestrictionLinearEquiv_fiberAct` and
  `galoisFiberRestrictionLinearEquiv_fiberAct'`: this isomorphism intertwines the action of
  `σ ∈ Gal(Ω/L)` with the action of `σ` viewed in `Gal(Ω/K)` (or of any `τ ∈ Gal(Ω/K)` with
  the same values). Proof: apply `galoisFiberUpperStarIsoOfCompEq_inv_fiberAct` over `L` and over `K`;
  the two morphisms `Scheme.pointSmallEtaleHom` agree by `pointSmallEtaleHom_congr`, since `σ`
  and its restriction of scalars have the same underlying ring map.

## The local and generic Galois modules

Section `Boundary`. The isomorphism `torsionBoundaryModuleAddEquiv` is the composite of

1. `torsionBoundaryModuleFiberEquiv`: `(torsionBoundaryModule Λ F Q).V` is by definition the
   fibre, at the Galois point of `K_Q`, of the presheaf of abelian groups underlying the pullback
   of `F` (the identity, with the action described by `torsionBoundaryModuleFiberEquiv_ρ`, also
   by definition);
2. `torsionBoundaryForgetEquiv`: `presheafFiberForgetAddEquiv` for this presheaf, equivariant by
   `torsionBoundaryForgetEquiv_presheafFiberAct`;
3. `torsionBoundaryRestrictionEquiv`: `galoisFiberRestrictionLinearEquiv` for
   `K(C) ⊆ K_Q ⊆ K(C)^sep`, `g = curveGenericPoint C U` and `h = henselianPoint C U W Q`,
   followed by the identification `torsionGenericMonodromyFiberEquiv` of the Galois fibre over
   `K(C)` with `torsionGenericMonodromy Λ U F` (the identity, equivariant by definition:
   `torsionGenericMonodromyFiberEquiv_fiberAct`). Its equivariance
   `torsionBoundaryRestrictionEquiv_fiberAct` comes from
   `galoisFiberRestrictionLinearEquiv_fiberAct'`.

`torsionBoundaryModuleAddEquiv_apply` and `torsionBoundaryRestrictionEquiv_apply` (with
`torsionBoundaryRestrictionEquiv_eq`) unfold the composites elementwise, and
`torsionBoundaryModuleAddEquiv_ρ` chains the three equivariance statements.

The elementwise unfoldings are proved as chains of separately stated equations, and
`DFinsupp.instEquivLikeLinearEquiv` is disabled in the file, so that the kernel compares terms
built with the same instances; with a single `rfl` the kernel check does not terminate in
reasonable time.

## Origin

The comparison is the standard one between fibre functors: Laumon 1987, Remarque (2.1.2.1),
p. 152, identifies sheaves on the generic point of a henselian trait with representations of its
Galois group through the fibre at a geometric generic point; here the henselian trait's generic
point `Spec K_Q` maps to the generic point of `C`, the geometric point `Spec K(C)^sep` is shared,
and the decomposition group `Gal(K(C)^sep/K_Q)` acts on the common fibre through its inclusion in
`Gal(K(C)^sep/K(C))`. The general constructions are derived from the fibre comparison for
pullbacks `Etale.upperStarCompSheafFiberIso` and its germ description in weil-conjectures
(`WeilConjectures.SixFunctors.Etale.Derived.Kunneth.Limits.DescentStalk`).
