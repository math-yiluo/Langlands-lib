# Representability of the Picard functor of a proper scheme over a field: proof

The module `Langlands.AlgebraicGeometry.Picard.FieldPicardFunctorRepresentabilityProof` proves
`Langlands.AlgebraicGeometry.Picard.FieldPicardFunctorRepresentabilityStatement` with the
theorem `fieldPicardFunctorRepresentability`. For a field `k` and a proper morphism
`p : Y ⟶ Spec k`, the relative Picard functor `(AlgebraicGeometry.picardFunctor p).obj` of the
WeilConjectures package is represented by a separated `k`-scheme locally of finite type.

## Source

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, §8.2, Theorem 3 (Murre, Oort; printed p. 211,
PDF p. 218).

The module does not repeat the proof of the theorem. The Library already proves it for its own
model of the Picard functor (`Langlands.AlgebraicGeometry.Picard.fieldPicardSheafRepresentability`,
for `RelativePicard.classSheafPresheaf`). This module identifies the two models.

## The two models

- `AlgebraicGeometry.picardFunctor p` (WeilConjectures package,
  `WeilConjectures/AlgebraicGeometry/Picard/Defs.lean`) is the fppf sheafification of the
  presheaf `AlgebraicGeometry.picardPresheaf p : T ↦ Pic (Y ×_k T)`. Here
  `AlgebraicGeometry.Scheme.Pic` is the set of isomorphism classes of sheaves of modules that
  satisfy `SheafOfModules.IsInvertible`, meaning they are trivial over the opens of a cover.
  Its maps are pullbacks along `AlgebraicGeometry.baseChangeMap`.
- `RelativePicard.classSheafPresheaf p` (`Langlands/AlgebraicGeometry/Picard/RelativePicardSheaf.lean`)
  is the fppf sheafification of `RelativePicard.classPresheaf p : T ↦ Group (T ×_k Y)`. Here
  `Group` is the group of isomorphism classes of sheaves of modules with a tensor inverse
  (`Langlands/AlgebraicGeometry/Picard/Basic.lean`). Its maps are pullbacks along
  `(relativeSpace p).map`.

Both use Mathlib's category of sheaves of modules `X.Modules` and its pullback functor
`Scheme.Modules.pullback`.

## Declarations and proofs as implemented

- `isLocallyFreeRankOne_iff_isInvertible`: `IsLocallyFreeRankOne M` (local triviality after
  restriction to opens) is equivalent to `SheafOfModules.IsInvertible M`.
  - Forward: choose, for every point `x`, an open `U x` containing `x` over which `M` is
    trivial. These opens cover the scheme. Restriction to an open agrees with pullback along
    its inclusion (`Scheme.Modules.restrictFunctorIsoPullback`). The WeilConjectures lemma
    `Scheme.Modules.overIsoUnitOfPullbackIotaIso` turns this into a trivialization of
    `M.over (U x)`. `SheafOfModules.isInvertible_of_forall_over_unit` concludes.
  - Backward: `Scheme.Modules.exists_mem_over_iso_unit` and
    `Scheme.Modules.pullbackIotaUnitIsoOfOverIso` give local trivializations after pullback,
    hence after restriction.
- `tensorInvertible_iff_isInvertible`: combines the previous equivalence with
  `locallyFreeRankOneIffTensorInvertible`. A sheaf of modules has a tensor inverse if and only
  if `SheafOfModules.IsInvertible` holds.
- `picToGroup X : X.Pic → Group X` sends a class to the class of the same sheaf of modules.
  - Injective (`picToGroup_injective`): both sides identify classes exactly when the sheaves
    are isomorphic (`Scheme.Pic.eq_iff_nonempty_iso`, `classOf_eq_iff`).
  - Surjective (`picToGroup_surjective`): the chosen representative of a class in `Group X`
    is invertible by the previous point, and `Scheme.Pic.mk` of it maps to the class.
  - Compatible with pullback (`picToGroup_map`): both pullbacks are computed with
    `Scheme.Modules.pullback`.
- `pic_map_bijective_of_iso`: pullback of classes along an isomorphism of schemes is
  bijective, with inverse the pullback along the inverse (`Scheme.Pic.map_comp`,
  `Scheme.Pic.map_id`).
- `relativeSpace_map_pullbackSymmetry_hom`: the identification
  `pullbackSymmetry : T ×_S X ≅ X ×_S T` intertwines `(relativeSpace f).map h` and
  `baseChangeMap f h`. Checked on the two projections of the fibre product.
- `picardPresheafIsoClassPresheaf f : picardPresheaf f ≅ RelativePicard.classPresheaf f`. At
  `T`, the component is `picToGroup` composed with pullback along `pullbackSymmetry`, a
  bijection by the two previous points. Naturality follows from `picToGroup_map`,
  `Scheme.Pic.map_comp` and `relativeSpace_map_pullbackSymmetry_hom`.
- `picardFunctorIsoClassSheafPresheaf f : (picardFunctor f).obj ≅ RelativePicard.classSheafPresheaf f`
  is the image of `picardPresheafIsoClassPresheaf f` under fppf sheafification, as presheaves.
- `fieldPicardFunctorRepresentability`: `fieldPicardSheafRepresentability`, applied to `p`
  viewed as an object of `Over (Spec k)`, gives a separated scheme `P` locally of finite type
  and a representation of `RelativePicard.classSheafPresheaf p` by `P`. Composing that
  representation with the inverse of `picardFunctorIsoClassSheafPresheaf p`
  (`Functor.RepresentableBy.ofIso`) gives a representation of `(picardFunctor p).obj`.
