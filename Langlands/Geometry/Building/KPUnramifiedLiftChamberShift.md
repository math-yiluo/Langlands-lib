# Shifting a point of the apartment into a chamber

Module `Langlands.Geometry.Building.KPUnramifiedLiftChamberShift`.
All declarations are in namespace
`Langlands.Geometry.Building.ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift`, at an
arbitrary universe `u`, except the private segment lemma.

## Setting

As in the module `KPUnramifiedLiftParahoricDescent`: `L : t.ApartmentLift` is a special-torus
apartment lift of building data `P` of `G` over `F`, `K = UnramifiedClosure F`, and
`ι = rationalExtend F K G`. For a real cocharacter `v` of the maximal split torus `S` of `P`,
`L.descentVector v = v_K` is its image in the real cocharacters of the special torus `T_K`
(`descentCocharacterMap` along `t.f : S → T`). `G(K)ᵐᶜ_{x,r}` and `G(K)_{x,0}` are the minimal
congruent and the standard Moy–Prasad groups of `L.buildingData`, and `P_y = P.parahoricAt y`.

## Main results

- `e_vadd`: `e (v + y) = v_K + e y` for every real cocharacter `v` of `S` and every point `y`.
- `filtration_le_filtration_vadd`: if `r ≤ s + b(v_K)`, then
  `U_{b, e y, s} ⊆ U_{b, e (v + y), r}`.
- `minimalCongruentMoyPrasad_le_moyPrasad_zero_vadd`: if `b(v_K) ≥ -r` for every relative root
  `b` of `T_K`, then `G(K)ᵐᶜ_{e y, r} ⊆ G(K)_{e (v + y), 0}`.
- `exists_regular_vadd`: for `r > 0` and every point `x` there is `v` such that `v + x` lies on no
  affine root hyperplane of `P` and `b(v_K) ≥ -r` for every relative root `b` of `T_K`.
- `exists_chamber_comap_minimalCongruentMoyPrasad_le`: if `P` satisfies the apartment axioms and
  `r > 0`, there are a chamber `C` of the affine root system of `P` and a point `x' ∈ C` with
  `ι⁻¹(G(K)ᵐᶜ_{e x, r}) ⊆ P_{x'}`.

## Proofs

- `e_vadd`: the point `v_K + e y` of the apartment over `K` is fixed by `Aut(K/F)`
  (`RootFunctionFamily.galoisAction_vadd`, `galoisCocharacterAction_descentCocharacterMap` and
  `L.fixed`), and its restriction to `S` is `v + y`
  (`torusFieldRestrictedRootFunctionFamily_descent_vadd` and `L.restrict`). The point `e (v + y)`
  has the same two properties, and fixed points with equal restrictions are equal
  (`unramified_eq_of_torusFieldRestricted_eq`, KP §9.6).
- `filtration_le_filtration_vadd`: by `e_vadd`, the valuation of `u ∈ U_b(K)` at `e (v + y)` is
  its valuation at `e y` plus `b(v_K)` (`RootFunctionFamily.vadd_apply`).
- `minimalCongruentMoyPrasad_le_moyPrasad_zero_vadd`: the torus part decreases in the depth
  (`minimalCongruentTorusFiltration_antitone`), each root factor is handled by the previous
  result with `s = r`, and the two Moy–Prasad groups agree at depth zero
  (`minimalCongruentMoyPrasad_zero`).
- `exists_regular_vadd`: the affine roots of `P` form a locally finite reflection arrangement
  (`isLocallyFiniteReflectionArrangement_of_hasOppositeFactorPairs` with `hasOppositeFactorPairs`),
  so `x` lies in the closure of the facet of a regular point `c`
  (`IsLocallyFiniteReflectionArrangement.exists_regularPoint_closure`). For `0 < s ≤ 1` the point
  `s (c - x) + x` is regular: every affine root `ψ` takes the value `s ψ(c) + (1 - s) ψ(x)`
  there, and `ψ(x)` is zero or has the sign of `ψ(c) ≠ 0`. Lift `c - x` to a real cocharacter
  `v₀` and bound `|b(v₀,K)|` by `M` over the finitely many relative roots `b` of `T_K`; then
  `v = s v₀` with `s = min(1, r/(max(M, 0) + 1))` works.
- `exists_chamber_comap_minimalCongruentMoyPrasad_le`: take `x' = v + x` from the previous
  result and `C` the facet of `x'`, a chamber because `x'` is regular. Then
  `ι⁻¹(G(K)ᵐᶜ_{e x, r}) ⊆ ι⁻¹(G(K)_{e x', 0}) = P_{x'}` by the third result and
  `comap_moyPrasad_zero` (module `KPUnramifiedLiftParahoricDescent`).
