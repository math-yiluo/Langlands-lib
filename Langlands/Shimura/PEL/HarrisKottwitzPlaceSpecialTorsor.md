# Torsors on geometric special fibres of place models

## Setting

`F` is a number field, `v` a finite place of `F` and `O` the valuation ring of `F` at `v`
(`HeightOneSpectrum.valuationSubringAtPrime F v`). As in the module
`HarrisKottwitzSpecializationActions`, `A = localClosureIntegers v`, with
`tA : Spec A ⟶ Spec O` and the closed point `ts : Spec (residue field of A) ⟶ Spec A`. For a
scheme `X` with `fX : X ⟶ Spec O`:

- `placeStrictModel v fX` is the base change `pullback fX tA`;
- `placeGeometricSpecialFibre v fX` is its fibre `pullback (pullback.snd fX tA) ts` over
  `ts`;
- `placeGeometricSpecialProjection v fX` is the projection of the geometric special fibre to
  `X`.

A morphism `Φ : Y ⟶ X` with `hΦ : Φ ≫ fX = fY` induces `placeStrictModelMap v fX fY Φ hΦ`
and `placeGeometricSpecialFibreMap v fX fY Φ hΦ` (module `HarrisKottwitzPlaceModelNaturality`).

## The special fibre square

- `placeStrictModelMap_isPullback`: the square formed by `placeStrictModelMap`, the two first
  projections and `Φ` is a pullback. The rectangle obtained by placing it beside the
  pullback square of `fX` and `tA` is the pullback square of `fY = Φ ≫ fX` and `tA`.
  Pullback cancellation (`IsPullback.of_right`) then gives the claim.
- `placeGeometricSpecialFibreMap_isPullback_strict`: the same argument one step up, with
  `pullback.snd fY tA`, `pullback.snd fX tA` and `ts`.
- `placeGeometricSpecialFibreMap_isPullback`: stacking the two squares
  (`IsPullback.paste_vert`) and transposing gives
  `IsPullback (placeGeometricSpecialProjection v fY) (placeGeometricSpecialFibreMap v fX fY Φ hΦ)
  Φ (placeGeometricSpecialProjection v fX)`. So the geometric special fibre of `Y` is the
  base change of `Φ` along the projection of the geometric special fibre of `X`.
- `placeGeometricSpecialFibreMap_comp`: for `Ψ : Z ⟶ Y` over `Spec O` (`hΨ`) and
  `Θ : Z ⟶ X` over `Spec O` (`hΘ`) with `Ψ ≫ Φ = Θ` (`hΨΦ`), the maps of geometric special
  fibres compose: the map of `Ψ` followed by the map of `Φ` is the map of `Θ`. The proof
  compares the projections of the iterated pullbacks.

## The special action

Let `Γ` be a group and `Q : Action X.Etale Γ`, and let `fQ : Q.V.left ⟶ Spec O` be a
structure map of the total scheme with `hY : Q.V.hom ≫ fX = fQ`. The map `fQ` is a parameter,
so that the total scheme may carry its own given structure map, equal to but not
definitionally `Q.V.hom ≫ fX`.

- `deck_comp_structure`: under `hY`, every deck transformation `(Q.ρ g).asHom.left` is a
  morphism over `Spec O`, since it commutes with `Q.V.hom`.
- `placeSpecialAction v fX Q fQ hY : Action (placeGeometricSpecialFibre v fX).Etale Γ` is the
  action `pullbackSquareAction` (module `EtaleTorsorPullbackSquare`) on the square
  `placeGeometricSpecialFibreMap_isPullback` for `Φ = Q.V.hom`. Its total scheme is the
  geometric special fibre of `Q.V.left` (with structure map `fQ`), and its structure map is
  the map of geometric special fibres induced by `Q.V.hom`. The element `g` acts by the map
  of geometric special fibres induced by `(Q.ρ g).asHom.left`. The two hypotheses of
  `pullbackSquareAction` are `placeGeometricSpecialFibreMap_comp` and
  `placeGeometricSpecialFibreMap_over`. The simp lemmas `placeSpecialAction_V_left`,
  `placeSpecialAction_V_hom` and `placeSpecialAction_ρ_left` hold by definition.
- `placeSpecialAction_isFiniteGeometricTorsor`: if `Q` is a finite geometric `Γ`-torsor over
  `X` (`hQ`), then `placeSpecialAction v fX Q fQ hY` is a finite geometric `Γ`-torsor over
  the geometric special fibre of `X`. This is `pullbackSquareAction_isFiniteGeometricTorsor`.

## Use

For a finite étale model of a Galois covering of level schemes, with the model deck action of
`TraitModelDeckAction`, this gives the torsor on the geometric special fibres along which the
trace of the covering is taken on the special fibre.
