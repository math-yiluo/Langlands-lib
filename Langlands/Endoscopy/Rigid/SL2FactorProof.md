# The pairing term of (5.1) for `SL₂` is `±1` on `SL₂` and `±i` on its quaternion form

Module: `Langlands.Endoscopy.Rigid.SL2FactorProof`.

The theorem `Langlands.Endoscopy.Rigid.SL2.sl2RigidPairing` proves
`Langlands.Endoscopy.Rigid.SL2.SL2RigidPairingStatement` of
`Langlands/Endoscopy/Rigid/SL2FactorStatement.lean`. In the setting of that statement
(`G = SL₂` with `Z(K)` of order `2`, a quadratic extension `E/F` embedded in `K` by `τ`, a
refined endoscopic datum refining `quadraticDatum τ q hq h₂` with `H ≅ E¹`, and a rigid inner
twist `t` realized by `Z`), every pairing term `b` of Kaletha's normalized factor (5.1) at
`(γ, δ')` satisfies `b² = 1` when the class `[z]` of `t` is trivial and `b² = -1` when it is
not; consequently a value `v` of (5.1) for `ṡ` is a value for `ṡ⁻¹` when `[z]` is trivial and
`-v` is one when it is not. This is the computation of T. Kaletha, *Rigid inner forms of real
and p-adic groups*, Ann. of Math. 184 (2016) (source id `kaletha-rigid-inner-forms-2016`),
§5.4 (printed pp. 609–610), where `Ȳ_{+,tor} ≅ ½ℤ/2ℤ`: the proof below shows that the class
`ι⁻¹(c)` of the invariant lies in the image of `X_*(S)` (the subgroup `ℤ/2ℤ`) exactly when `[z]`
is trivial.

## Declarations

- `normOneIsoOfMaximal`: from a maximal torus `iH : S_H → H` that is an isomorphism, an
  isomorphism `f : S_H → S` of commutative group schemes and `H ≅ E¹`, the isomorphism
  `S ≅ E¹`.
- `sq_apply_mk`: `ṡ_S(ȳ)² = ṡ_S(2ȳ)` for a character `ṡ_S` of `Ȳ_+`.
- `neg_one_zpow_sq`: `((-1)^k)² = 1` in `ℂˣ`.
- `rigidFactorTerms_sq`: part (i), with every hypothesis of the statement as a binder.
- `sl2RigidPairing`: the statement; part (ii) is `isRigidFactorValue_inv_of_sq`
  (`Langlands.Endoscopy.Rigid.SL2PairingInverse`) applied to part (i).

## Proof of part (i)

Unpack `IsRigidFactorTerms`: an object `XS = [Z → S]` of `𝒯`, the maximal torus
`iH : S_H → H`, the isomorphism `f : S_H → S`, the bijective equivariant `κ : S(K) → G(K)_δ`
on `K`-points, a class `c ∈ H¹(u → W, Z → S)` with `κ_*(c) = inv(δ, δ')`, `j̄` and
`ṡ_S` with `IsTransportedRefinement`, and `b = torusPairing iotaT XS hXS c ṡ_S`.

1. **`S ≅ E¹`.** `H ≅ E¹` is a torus (`IsTorus.of_iso`,
   `WeilGm.normOne_isTorus_of_finite_separable`), so the maximal torus `iH` is an isomorphism
   (`IsMaximalTorus.isIso_of_torus`) and `normOneIsoOfMaximal` gives `e : S ≅ E¹`.
2. **Representatives.** Write `c = [z_c]` (`Quotient.out_eq`) and choose `ȳ ∈ X_*(S̄)` with
   image `ι⁻¹(c)` in `Ȳ_+` (`Submodule.mkQ_surjective`), so that `b = ṡ_S(ȳ)`.
3. **The sign of `ṡ_S` on `X_*(S)`.** The element `s` of the quadratic datum is non-trivial
   (`quadraticDatum_s_ne_one`), so the image of `ṡ` in `Z(Ĥ)` is non-trivial
   (`IsRefinedEndoscopicDatum.centerImage_ne_one`) and `ṡ_S` is non-trivial on the image of
   `X_*(S)` (`exists_sS_latticeMap_ne_one`). Some `σ₀ ∈ Γ` lies outside the index-two subgroup
   `quadraticSubgroup h₂ τ = Gal(K/τ(E))` (`quadraticSubgroup_index`) and acts by `-1` on
   `X_*(S)` (`normOne_torusAction`). With the coordinate `X_*(S) ≅ ℤ` of `normOneCoordinate`,
   `sS_latticeMap_eq_neg_one_zpow` gives `ṡ_S(q_* y) = (-1)^{coord y}`.
4. **Restriction to `u`.** Since `κ` is injective and carries `c` to `inv(δ, δ')`, the
   restriction of `z_c` to `u` is trivial exactly when that of the cocycle of `t` is
   (`restrictCocycle_eq_one_iff_of_map_eq_invariant`).
5. **`[z]` trivial.** Then the restriction of the cocycle of `t`, hence of `z_c`, is trivial
   (`restrictCocycle_eq_one_of_rigidH1_mk_eq_trivial`), so `ȳ = q_* d` for some `d ∈ X_*(S)`
   (`exists_latticeMap_eq_of_restrictCocycle_eq_one`) and `b = (-1)^{coord d}`, whose square
   is `1`.
6. **`[z]` non-trivial.** The `lifts` property at the level `(E/F, n)`
   (`exists_restrictCocycle_quadratic`) gives `n ≥ 1`, `ψ` and `λ ∈ X_*(S)` with
   `res_u z_c = ψ ∘ (u → u_{E/F,n})`, `q_* λ = n ȳ` and `ψ(δ_e(x)) = λ(x)` for `x ∈ μ_n`.
   - Every element `g` of `Z(K) ⊆ S(K)` has `g² = 1`: `κ(g)` lies in the group `Z_G(K)` of
     order `2` (`pow_card_eq_one'`) and `κ` is injective.
   - For `x ∈ μ_n`, `λ(x) = ψ(δ_e(x))` is a value of `res_u z_c` (the projection
     `u → u_{E/F,n}` is surjective by `hsurj`), so it lies in `Z(K)` (`restrictCocycle_mem`)
     and `(2λ)(x) = λ(x)² = 1` (`cocharacterEval_zsmul`). Hence `2λ = n d` for some `d`
     (`exists_zsmul_eq_of_cocharacterEval_eq_one`), and `n q_* d = 2 n ȳ` gives
     `q_* d = 2ȳ` since `X_*(S̄)` is torsion-free (`zsmul_cancel_of_isTorus`).
   - So `b² = ṡ_S(2ȳ) = ṡ_S(q_* d) = (-1)^{coord d}` (`sq_apply_mk`). If `coord d = 2m` were
     even, then `d = 2d'` with `coord d' = m` and `ȳ = q_* d'`; the restriction of `z_c`, hence
     of the cocycle of `t`, to `u` would be trivial
     (`restrictCocycle_eq_one_of_latticeMap_eq`), and then `[z]` would be trivial by Hilbert 90
     for `SL₂` (`rigidH1_mk_eq_trivial_of_restrictCocycle_eq_one` with
     `exists_coboundary_of_iso_specialLinear`), a contradiction. So `coord d` is odd and
     `b² = -1`.

## Helper modules

- `Langlands.LinearAlgebra.SpecialLinearGaloisCoboundary`: Hilbert 90 for `SL_n`.
- `Langlands.Endoscopy.Rigid.SL2PairingLattice`: cocharacter lattices of tori and of the
  norm-one torus, the subgroup `Gal(K/τ(E))`.
- `Langlands.Endoscopy.Rigid.SL2PairingRefinement`: the value of `ṡ_S` on the image of
  `X_*(S)`.
- `Langlands.Endoscopy.Rigid.SL2PairingLifts`: the restriction to `u` of rigid classes of a
  torus `S ≅ E¹` through the `lifts` property of `IsKalethaTorusFamily`.
- `Langlands.Endoscopy.Rigid.SL2PairingCohomology`: rigid classes with trivial restriction to
  `u`, and `H¹(Γ, G(K)) = 1` for `G ≅ SL_n`.
- `Langlands.Endoscopy.Rigid.SL2PairingInverse`: part (ii) from part (i).
