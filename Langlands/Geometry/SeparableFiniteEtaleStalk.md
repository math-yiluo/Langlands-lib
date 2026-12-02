# Stalks of finite étale direct images at separably closed geometric points

Module `Langlands.Geometry.SeparableFiniteEtaleStalk` (namespace
`Langlands.Geometry.SeparableFiniteEtaleStalk`).

This module carries two facts about stalks of étale sheaves from geometric points with
algebraically closed residue field to geometric points `Spec Ω ⟶ S` with `Ω` only separably
closed. The comparison rests on one property of étale morphisms.

## Lifts factor through separably closed points

`exists_lift_of_comp_specMap`, `bijective_specMap_comp_lift`. Let `g : W ⟶ S` be étale,
`s : Spec Ω ⟶ S` with `Ω` separably closed and `ι : Ω →+* Ω'` a field embedding. Every lift
`y : Spec Ω' ⟶ W` of `Spec ι ≫ s` factors as `Spec ι ≫ x` for a unique lift `x : Spec Ω ⟶ W` of
`s`.

Proof: the lift `y` and `Spec ι` give a `Spec Ω`-morphism `Spec Ω' ⟶ W ×_S Spec Ω` to an étale
`Spec Ω`-scheme. Since `Ω` is separably closed, it factors through `Spec ι`
(`exists_specAlgebraMap_comp_eq` of
`WeilConjectures.AlgebraicGeometry.GaloisPointGeometricComparison`, applied with the separably
closed field `Ω` over itself); the factorization is a section of `W ×_S Spec Ω ⟶ Spec Ω`, because
precomposition with `Spec ι` is injective on morphisms out of `Spec Ω`
(`specMap_comp_injective`), and its first projection is the lift `x`. The same injectivity gives
uniqueness.

## Maps of stalks along morphisms of geometric points

`precompHom a h` is the morphism of points `pointSmallEtale s' ⟶ pointSmallEtale s` of the small
étale site of `S` given by `a : Spec Ω' ⟶ Spec Ω` with `h : a ≫ s = s'`. It uses
`Scheme.pointSmallEtalePrecomp s a` from
`WeilConjectures.AlgebraicGeometry.GeometricPointFieldExtension`, transported along `h`.
On fibre functors it sends a lift `x` of `s` to the lift `a ≫ x` of `s'`. Its maps of stalks
(`GrothendieckTopology.Point.Hom.presheafFiber`) send the germ of a section at `x` to the germ of
the same section at `a ≫ x` (`toPresheafFiber_precompHom`, `precompHom_apply`).

* `precompHom_comp_apply`, `precompHom_id_apply`: the maps of stalks along `a` and then along `b`
  are the map along `b ≫ a`; the map along the identity is the identity (for presheaves of
  modules, checked on germs, which are jointly surjective).
* `isIso_precompHom`, `bijective_precompHom_apply`: for `a = Spec ι` with `Ω` separably closed,
  `precompHom a h` is an isomorphism of points, using `Scheme.isIso_pointSmallEtalePrecomp_hom`
  from `WeilConjectures.AlgebraicGeometry.GeometricPointFieldExtensionIso` and `Point.isoMk`.
  Hence its maps of stalks are bijective.

## Restriction of germs of a direct image

For any morphism `f : X ⟶ Y`, a geometric point `y : Spec Ω ⟶ Y` with `Ω` separably closed and a
geometric point `t` of `X` over `y`, `stalkRestrict f y t A G` restricts germs of `f_* G` at `y` to
germs of `G` at `t`: a section of `G` over `U ×_Y X`, for a pointed étale neighbourhood `(U, u)`
of `y`, is a section over the pointed étale neighbourhood `(U ×_Y X, (u, t))` of `t`
(`baseChangeNbhd`). Both are the constructions `Etale.baseChangeNbhd` and `Etale.stalkRestrict` of
`WeilConjectures.SixFunctors.Finite.Stalk`, extended from algebraically closed to separably closed
point fields. Both allow any morphism `f`, and for `Ω` algebraically closed the definitions agree
with the imported ones. Finiteness enters the product formula below.

* `toPresheafFiber_stalkRestrict`: `stalkRestrict` on the germ of a section over `(U, u)` is the
  germ of the same section at `(U ×_Y X, (u, t))`.
* `presheafFiber_precompHom_stalkRestrict`, `stalkRestrict_precompHom_apply`: for
  `a : Spec Ω' ⟶ Spec Ω`, restricting a germ of `f_* G` to `t` and moving it along `a` equals
  moving it along `a` to `a ≫ y` and restricting it to `a ≫ t`. On germs this reduces to the
  equality of points `(a ≫ u, a ≫ t) = a ≫ (u, t)` of `U ×_Y X` (`basePt_precompHom`).

## The stalk formula

* `bijective_stalkRestrict_of_isAlgClosed`: for `f` finite and `Ω` algebraically closed, the map
  `v ↦ (stalkRestrict f y t v)_t` from the stalk of `f_* G` at `y` to the product of the stalks of
  `G` at the geometric points `t` of `X` over `y` is bijective. This is the isomorphism
  `Etale.stalkIsoPi` of `WeilConjectures.SixFunctors.Finite.Stalk` followed by
  `ModuleCat.piIsoPi`.
* `bijective_stalkRestrict`: the same for `f` finite étale and `Ω` separably closed. Let `Ω̄` be an
  algebraic closure of `Ω` and `a = Spec (Ω → Ω̄)`. The map along `a` from the stalk of `f_* G` at
  `y` to the stalk at `a ≫ y` is bijective (`bijective_precompHom_apply`), the geometric points of
  `X` over `y` correspond bijectively to those over `a ≫ y` through `t ↦ a ≫ t`
  (`bijective_specMap_comp_lift`, as `f` is étale), the maps along `a` of the stalks of `G` are
  bijective, and restriction commutes with these maps (`stalkRestrict_precompHom_apply`). So the
  map at `y` is conjugate to the map at `a ≫ y`, which is bijective by the algebraically closed
  case.
