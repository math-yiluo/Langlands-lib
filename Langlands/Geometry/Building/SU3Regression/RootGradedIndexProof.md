# The quasi-split `SU_3`: graded indices of the affine root groups (proof)

This module proves `Langlands.Geometry.Building.SU3RootGradedIndexStatement` as
`Langlands.Geometry.Building.su3RootGradedIndex`. The statement is Kaletha–Prasad,
*Bruhat–Tits theory*, Lemma 3.2.5 (printed p. 150), in the form of the module
`Langlands.Geometry.Building.SU3Regression.RootGradedIndex`. Let `F` be a nonarchimedean local
field and `E/F` a separable quadratic extension. Let `G = HermitianRoot.SchemeModel.groupScheme
F E H w hw` with middle index `Unit`, and let `B` be any valuation building datum of `G`. Then
for every relative root `b` and every affine function `ψ` on the apartment with derivative `b`,

```text
[U_ψ : U_{ψ+}] = q ^ (e₁ + e₂),   q = #𝓀[F],
```

where `U_ψ` and `U_{ψ+}` are the affine root groups of KP Definition 6.3.1, `Ψ` is the set of
affine roots of KP Definition 6.3.4 (`B.affineRoots`), and `e₁ = 0` if `ψ ∉ Ψ`; if `ψ ∈ Ψ`, then `e₁ = 2` when `2b` is a relative root and `E/F` is
unramified, and `e₁ = 1` otherwise. `e₂ = 1` if `2b` is a relative root and `2ψ ∈ Ψ`, and
`e₂ = 0` otherwise. The proof uses no hypothesis on the datum or on the residue
characteristic.

## Declarations

* `KPApartmentData.relIndex_affineRootGroupPlus_eq_filtration`: let `e : Parameters c ≃* U_α(k)`
  be quadratic root parameters whose depth at a point `x` of the apartment is `depthA w`. Then
  `[U_ψ : U_{ψ+}]` is the index of `filtrationPlus w (ψ(x))` in `filtration w (ψ(x))`.
  `U_ψ` and `U_{ψ+}` are described at `x` by `KPApartmentData.mem_affineRootGroup_iff` and
  `mem_affineRootGroupPlus_iff` (module `Langlands.Geometry.Building.KPApartment`). So they are
  the images of the two filtrations under the injective homomorphism `Parameters c → G(k)`, and
  `Subgroup.relIndex_map_map_of_injective` applies.
* `KPApartmentData.relIndex_affineRootGroupPlus_eq_centralFiltration`: the same for a root
  `α` whose points are the images of the central parameters, with depth `depthDouble w`, and the
  central filtrations.
* `KPApartmentData.relIndex_affineRootGroupPlus_of_reindexOrder`: a formula for the indices in
  terms of the membership of `ψ` and `2ψ` in `Ψ` transfers from `D.reindexOrder h` to `D`.
* `AlgebraicSU3RootCoordinates.relIndex_affineRootGroupPlus_eq_residueIndex`: the graded
  indices at the coordinate origin, in terms of residue indices of the coordinate valuation.
  Let `C` be `SU_3` rank-one coordinates of a relative root `b` whose relative roots are
  `±b, ±2b`, with Weyl point in the normalizer. Let `w` be a conjugation-invariant
  norm-calibrated valuation of `C.extension`. Then for every relative root `c` and every `ψ`
  with derivative `c`, `[U_ψ : U_{ψ+}] = f₁ · f₂`. If `ψ ∉ Ψ`, then `f₁ = 1`. If `ψ ∈ Ψ`, then
  `f₁` is `residueIndex w` when `2c` is a relative root and `residueIndex (w|_{C.base})`
  otherwise. `f₂` is `residueIndex (w|_{C.base})` if `2c` is a relative root and `2ψ ∈ Ψ`, and
  `1` otherwise.
* `su3RootGradedIndex_of_base`: the formula for every `ValuationBuildingData` of `G`.
* `su3RootGradedIndex : SU3RootGradedIndexStatement`.

## Proof of `relIndex_affineRootGroupPlus_eq_residueIndex`

Let `x = C.coordinateOrigin` be the coordinate origin of the apartment (module
`Langlands.Geometry.Building.ValuedSU3CoordinateAssembly`). By
`AlgebraicSU3RootCoordinates.coordinateOrigin_depths` and `coordinateOrigin_double_depths`, the
value at `x` of the root `±b` at coordinates `p` is `depthA w p = w(p.second)/2`. The value of
the root `±2b` at the central coordinates `(0, v)` is `depthDouble w = w(v)`. The Weyl point
sends `b` to `-b` (`C.weylNormalizer_root`), so `-b` and `-2b` are relative roots
(`weylAction_mapsTo_relativeRoots`). Since the character lattice is torsion free, `4b` and
`-4b` are not relative roots.

For a sign `a = ±b` with coordinates `R` (`C.positive` or `C.negative`):

* For `ψ` with derivative `a`, the index is the graded index of the root filtration at `ψ(x)`
  (`relIndex_affineRootGroupPlus_eq_filtration`). By
  `SU3Root.Parameters.relIndex_filtrationPlus` (module
  `Langlands.GroupScheme.Examples.SU3RootGradedIndex`) this is `residueIndex w` if `ψ(x)` is a
  quotient jump, times `residueIndex (w|_{C.base})` if `2ψ(x)` is a central jump. By
  `RootUnitaryCoordinates.mem_affineRoots_iff_coordinateDepthJump` (module
  `Langlands.Geometry.Building.CoordinateAffineRootJumps`), `ψ ∈ Ψ` exactly when `ψ(x)` is a
  quotient jump. By `RootUnitaryCoordinates.mem_affineRoots_double_iff_centralDepthJump`
  (module `Langlands.Geometry.Building.UnitaryDoubleAffineRootJumps`), `2ψ ∈ Ψ` exactly when
  `(2ψ)(x) = 2ψ(x)` is a central jump. The latter uses that `4a` is not a root.
* For `ψ` with derivative `2a`, the index is the graded index of the central filtration at
  `ψ(x)` (`relIndex_affineRootGroupPlus_eq_centralFiltration`, with `R.double`). By
  `SU3Root.Parameters.relIndex_centralFiltrationPlus` this is `residueIndex (w|_{C.base})` if
  `ψ(x)` is a central jump and `1` otherwise. By
  `mem_affineRoots_double_iff_centralDepthJump`, `ψ ∈ Ψ` exactly when `ψ(x)` is a central jump.

The four relative roots `b, -b, 2b, -2b` are the cases. For `c = ±b`, `2c` is a relative root.
For `c = ±2b`, `2c` is not, so `f₂ = 1` and `f₁ = residueIndex (w|_{C.base})` when `ψ ∈ Ψ`.

## Proof of `su3RootGradedIndex_of_base`

Let `B` be the datum, with maximal split torus `i : S ⟶ G` and centralizer datum `Z`. Steps 1–4
are those of the proof of `su3AffineRoots_of_base` (module
`Langlands.Geometry.Building.SU3Regression.AffineRootsProof`).

1. **Conjugation and roots.** `maximalSplitTorusConjugacy` and
   `HermitianRoot.SchemeModel.isMaximalSplitTorus_cocharacter` give `g ∈ G(F)` and
   `e : S ≅ 𝔾_m` with `i ≫ inn(g) = e ≫ cocharacter`. The centralizer `Z.Z` is a torus. With
   `b = conjRoot e`, `relativeRoots_image_of_transport` and
   `HermitianRoot.SchemeModel.relativeRoots_cocharacter` give `Φ(S, G) = {b, -b, 2b, -2b}`, and
   `b` is indivisible.
2. **Coordinates.** `algebraicSU3RootCoordinatesExistence` gives `SU_3` rank-one coordinates `C`
   for `b` with Weyl point in the normalizer. The valuation `w_C` of `C.extension` is
   `FieldTheory.henselianSeparableAddValuation` of the normalized valuation `v` of `F`. It is
   norm-calibrated (`IntegerValuation.isNormCalibrated_henselianSeparableAddValuation`) and
   conjugation invariant (`SU3Root.henselianSeparableAddValuation_quadratic_bar`). The apartment
   `A` is `B.apartment` reindexed to the integer order (`IntegerValuation.order_normalized`), and
   the compatibility hypothesis holds by `KPApartmentData.isOmegaCompatible_normalized`.
3. **Values.** For `α = conjCharacter Z g e he` and `z ∈ Z(F)`,
   `characterNormOrder v α z = ord(N_{E/F}(α(z_E)))/2`. Also
   `w_C(t) = characterNormOrder v α (C.corootPoint t)` for `t ∈ C.extension^×`, and
   `w_C(χ_C(z)) = characterNormOrder v α z` for the positive root character `χ_C`
   (`AlgebraicSU3RootCoordinates.eval_corootPoint`,
   `IntegerValuation.IsNormCalibrated.apply_rationalCharacterEval`,
   `IntegerValuation.characterNormOrder_eq_eval`).
4. **A uniformizer.** `exists_fieldOrderUnits_eq_one` gives `ϖ ∈ F^×` of order one. Then
   `w_C(ϖ) = 1` (`FieldTheory.henselianSeparableAddValuation_base`), so `ϖ² ≠ 1`.
5. **The base field is `F`.** `AlgebraicSU3RootCoordinates.algebraMap_base_surjective` (module
   `Langlands.Geometry.Building.SU3Regression.CoordinateBaseField`), applied with the unit `ϖ`,
   shows that `F → C.base` is surjective. Hence `[C.base : F] = 1` and
   `[C.extension : F] = 2`.
6. **Residue indices** (module `Langlands.FieldTheory.HenselianSeparableResidueIndex`).
   * `residueIndex (w_C|_F) = q` by `FieldTheory.residueIndex_comap_algebraMap_localField`.
     Since `F → C.base` is surjective, `residueIndex (w_C|_{C.base}) = q` as well
     (`SU3Root.residueIndex_comap_of_surjective`).
   * If `E/F` is unramified (`IsUnramifiedLocalQuadratic F E`: every norm has even order), then
     `w_C` is integer valued on `C.extension^×` by step 3. So
     `residueIndex w_C = q^[C.extension : F] = q²`
     (`FieldTheory.residueIndex_of_integer_values`).
   * If `E/F` is ramified, `w_C` is a normalized quadratic valuation
     (`SU3Root.IsNormalizedQuadraticValuation`). Its values on `C.base = F` are integers, and
     `ϖ` has value `1`. By `IsNormalizedQuadraticValuation.integral_or_ramified`, either `w_C`
     is integer valued on `C.extension^×` or it is a ramified quadratic valuation. The first
     alternative fails: take `y ∈ E^×` whose norm has odd order (`IsRamifiedLocalQuadratic`) and
     `z ∈ Z(F)` with `α(z_E) = y` (`exists_conjCharacter_eval_eq`). Then `w_C(χ_C(z))` is half
     an odd integer. So `w_C` is ramified: its values lie in `½ℤ`
     (`IsRamifiedQuadraticValuation.exists_half_integer`) and include `½`. Hence
     `residueIndex w_C = residueIndex (w_C|_F) = q`
     (`FieldTheory.residueIndex_of_half_integer_values`).
7. **Assembly.** `relIndex_affineRootGroupPlus_eq_residueIndex` for `A`, with the residue
   indices of step 6, gives the formula for `A`. Membership of `ψ` and `2ψ` decides each
   factor, so the formula reads `q^(e₁ + e₂)`.
   `KPApartmentData.relIndex_affineRootGroupPlus_of_reindexOrder` transfers it to
   `B.apartment`.

`su3RootGradedIndex_of_base` raises `maxHeartbeats` to `1600000`. `su3RootGradedIndex`
applies it to the given datum.

## Provenance

The statement is KP Lemma 3.2.5. KP prove it with the exact sequence
`1 → U_{2a}(k)_{2r}/U_{2a}(k)_{2r+} → U_a(k)_r/U_a(k)_{r+} → [U_a/U_{2a}]_r/[U_a/U_{2a}]_{r+} → 1`
(printed pp. 150–151), and they identify the outer terms with residue fields of `F` and `E`.
This module follows that route for the Library's objects. The exact sequence is the
homomorphism `firstHom` with central kernel in `SU3Root.Parameters.relIndex_filtrationPlus`. The
point of the apartment is the coordinate origin `C.coordinateOrigin`, not KP's point.
`U_ψ`, `U_{ψ+}` and `Ψ` do not depend on the point, so this changes nothing. The two steps not
in KP's proof are the identification `C.base = F` of the coordinate tower and the computation of
the residue indices of the Library's prolonged valuation. KP read the second from the
ramification of `E/F`. Both are proved in the imported modules
`Langlands.Geometry.Building.SU3Regression.CoordinateBaseField` and
`Langlands.FieldTheory.HenselianSeparableResidueIndex`.

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge University
  Press, 2023 (`kaletha-prasad-2023-bruhat-tits-new-approach`): Lemma 3.2.5 with its proof
  (printed pp. 150–151); Definition 6.3.1 and Definition 6.3.4
  (printed pp. 217–218).
