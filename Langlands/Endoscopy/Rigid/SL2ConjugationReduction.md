# Conjugating `δ'` in (5.1): the Kummer class of `x⁻¹ σ(x)` and its sign for `SL₂`

Module: `Langlands.Endoscopy.Rigid.SL2ConjugationReduction`, namespace
`Langlands.Endoscopy.Rigid`.

This module supplies the steps of the proof of
`Langlands.Endoscopy.Rigid.SL2.SL2RigidConjugationStatement`
(`Langlands/Endoscopy/Rigid/SL2FactorStatement.lean`) that do not use the lattice computations
of the norm-one torus; the proof itself is `Langlands.Endoscopy.Rigid.SL2.sl2RigidConjugation`
in `Langlands.Endoscopy.Rigid.SL2ConjugationProof`. The mathematics is the proof idea recorded
for that statement: conjugating `δ'` by `x` with `x⁻¹ σ(x)` central keeps `δ` and the torus `S`
in the factor (5.1) of T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of
Math. 184 (2016), §5.3 (source id `kaletha-rigid-inner-forms-2016`), replaces the conjugating
element `g` by `ψ⁻¹(x) g`, and multiplies the invariant by the class of the cocycle
`σ ↦ ψ⁻¹(x⁻¹ σ(x))` of `Γ = Gal(K/F)` with values in the centre. This is the cocycle behind the
character `κ` of J.-P. Labesse and R. P. Langlands, *L-indistinguishability for SL(2)*, Canad.
J. Math. 31 (1979), §2 (source id `labesse-langlands-1979-l-indistinguishability-sl2`).

Throughout, `t : RigidInnerTwist W G z` has twisting isomorphism `ψ` (`isoPoints t.iso` on
`K`-points), `x ∈ G'(K)` (`G' = t.target`) satisfies
`hx : ∀ σ, x⁻¹ * σ • x ∈ Subgroup.center _`, and `hlc` says that `σ ↦ σ • x` is locally
constant on `Γ`.

## The central cochain and the conjugated stable conjugate (section `Conjugation`)

- `smul_mem_center_of_mem`, `isoPoints_symm_mem_center`, `isoPoints_symm_smul_of_mem_center`:
  the Galois action preserves the centre, `ψ⁻¹` maps the centre of `G'(K)` into the centre of
  `G(K)`, and on central elements `ψ⁻¹` commutes with the Galois action (the twist of `t`
  changes `ψ⁻¹(σ c)` by conjugation by the cocycle of `t`, which is trivial on central
  elements).
- `conjCochain t x σ = ψ⁻¹(x⁻¹ σ(x))`. `conjCochain_mem_center`: it is central;
  `conjCochain_mul`: it is a `1`-cocycle of `Γ`; `conj_smul` expresses `σ(ψ⁻¹(x))` through
  the cocycle of `t` and `conjCochain`.
- `isLocallyConstant_of_comp_proj`: a function on `Γ` whose pullback along the continuous
  surjection `W → Γ` of compact Hausdorff spaces is locally constant is itself locally
  constant (`Topology.IsQuotientMap.of_surjective_continuous`).
- `isLocallyConstant_smul_of_stabilizer`: if `σ • x = x ↔ σ(r) = r` for some `r ∈ K`, then
  `σ ↦ σ • x` is locally constant, because the stabilizer contains the open subgroup fixing
  `F(r)`, a finite extension (`krullTopology_mem_nhds_one_iff`). This produces `hlc` from the
  hypotheses of the statement. `conjCochain_isLocallyConstant` follows.
- `conjStable t d hx hlc : StableConjugate t δ` is the stable conjugate with point
  `x δ' x⁻¹` and conjugating element `ψ⁻¹(x) g`, where `d` has point `δ'` and conjugating
  element `g`. Rationality of `x δ' x⁻¹` uses that `x⁻¹ σ(x)` is central; local constancy of
  the new invariant cochain uses `conj_smul` and `isLocallyConstant_of_comp_proj`.
  `conjStable_point` records the point.
- `invariantCocycle_conjStable`: the invariant cocycle of `conjStable` is the invariant cocycle
  of `d` multiplied by `conjCochain t x (W.proj w)`.
- `mem_pointCentralizer_of_mem_center`: central elements centralize `δ`.
- `sq_eq_one_of_mem_center_of_iso`: for `G ≅ SL₂` every central element of `G(A)` squares to
  `1`, since the centre of `SL₂(A)` consists of scalars `s` with `s² = 1`
  (`Matrix.SpecialLinearGroup.mem_center_iff`).
- `smul_eq_of_kummer`: let `ε` be a `1`-cocycle of `Γ` with `ε(σ)² = 1` and `ε(σ) = 1` exactly
  when `σ(r) = r`, where `σ(r) = ±r` for all `σ`. Then every value of `ε` is fixed by `Γ`. The
  proof evaluates the cocycle identity on `σ⁻¹ τ σ`, `τ σ` and `σ⁻¹ τ`, according to whether
  `σ` and `τ` fix `r`.

### Transport to the torus `S` (section `Torus`)

Here `κ : S →* Z_G(δ)` is a bijective Galois-equivariant homomorphism onto the centralizer of
`δ` (the map `affinePointsTarget` of the embedding `S → G` in (5.1)).

- `conjTorusValue κ hκ t hx σ = κ⁻¹(ψ⁻¹(x⁻¹ σ(x)))`, with `κ_conjTorusValue`
  (`κ (conjTorusValue σ) = conjCochain σ`), `conjTorusValue_mul` (cocycle identity),
  `conjTorusCocycle` (the Galois cocycle) and `conjTorusValue_isLocallyConstant`.
- `conjRigidCocycle κ hκ hκσ t hx hlc : RigidCocycle W S ZS` is its inflation to `W`
  (`inflateCocycle`, rigid by `isRigidCocycle_inflateCocycle`); `conjRigidCocycle_apply`.
- `map_mul_conjRigidCocycle`: if `κ_* c` is the invariant of `d`, then
  `κ_* (c · [conjRigidCocycle])` is the invariant of `conjStable t d hx hlc`.
- `conjTorusValue_eq_one_iff`: `conjTorusValue σ = 1 ↔ σ • x = x`.
- `conjTorusValue_sq`: for `G ≅ SL₂` the values square to `1`
  (`sq_eq_one_of_mem_center_of_iso`).
- `conjRigidCocycle_mk_eq_one_iff`: the class of `conjRigidCocycle` in `RigidH1 W S ZS` is
  trivial exactly when `σ ↦ conjTorusValue σ` is `σ ↦ y⁻¹ σ(y)` for some `y ∈ S(K)`. (The
  coboundary relation in `RigidH1` is that of cocycles on `W`; `W → Γ` is surjective.)

## Pairings (second section `Torus`)

For a family `iotaT` that is additive (`ι(a + b) = ι(a) ι(b)`, the property `additive` of
`IsKalethaTorusFamily`):

- `torusPairing_mul`: `⟨c k, s⟩ = ⟨c, s⟩ ⟨k, s⟩` for `torusPairing`.
- `torusFamily_zero`: `ι(0) = 1`.
- `torusPairing_one`: `⟨1, s⟩ = 1`.

## The factor (section `Factor`)

`isRigidFactorTerms_conj`: from `IsRigidFactorTerms … δ' a b`, for `δ'₂` with image
`x δ' x⁻¹` in `G'(K)`, it produces the data `δ`, `S` (`XS`, `hXS`, `ζS`, `iS`), `T_H`, `iH`,
`f`, `κ`, `jbar`, `sS` of the given terms, together with the properties of these data used
later (maximal tori, `f` an isomorphism, admissibility, compatibility of `z`, `κ` given by
`iS` on points, the square for `jbar`, `IsTransportedRefinement`), and
`IsRigidFactorTerms … δ'₂ a (b · ⟨[conjRigidCocycle], sS⟩)`. All data are kept; the stable
conjugate becomes `conjStable`, the class `c` becomes `c · [conjRigidCocycle]`
(`map_mul_conjRigidCocycle`), and the pairing term is multiplied by
`⟨[conjRigidCocycle], sS⟩` (`torusPairing_mul`).

## The sign for `S ≅ E¹` (section `Sign`)

Let `E/F` be finite, `T` a group scheme with `e : T ≅ E¹`, `a ∈ F^×` and `ρ ∈ K^×` with
`ρ² = a`. Let `ε` be a `1`-cocycle of `Γ` in `T(K)` with `ε(σ)² = 1` and `ε(σ) = 1` exactly
when `σ(ρ) = ρ`: this is the situation of `conjTorusValue` for `G ≅ SL₂` and `S ≅ E¹`, by
`conjTorusValue_sq`, `conjTorusValue_eq_one_iff` and the hypothesis `σ(x) = x ↔ σ(r) = r`.

- `normOnePointMap e : T(K) →* (E ⊗_F K)ˣ`, the composite of `e` with
  `WeilGm.normOneUnitMap` (`Langlands.GroupScheme.Torus.NormOneTensorUnits`);
  `normOnePointMap_injective`, `normOnePointMap_smul` (equivariance for `tensorAction`) and
  `exists_normOnePointMap_eq` (every unit of norm `1` is a value).
- `apply_eq_or_eq_neg_of_sq`: `σ(r) = ±r` for a square root `r` of an element of `F`.
- `normOnePointMap_kummer`: in `(E ⊗_F K)ˣ`, `ε(σ) = (1 ⊗ ρ) · σ(1 ⊗ ρ)⁻¹`. When `σ(ρ) = ρ`
  both sides are `1`. Otherwise the right side is `-1`, and `ε(σ)` is a Galois-fixed
  (`smul_eq_of_kummer`) square root of `1` other than `1`, hence `-1`
  (`WeilGm.eq_neg_one_of_fixed`).
- `exists_coboundary_of_mem_range_norm`: for `[E : F] = 2` and `a ∈ N(E^×)`, `ε` is
  `σ ↦ y⁻¹ σ(y)` for some `y ∈ T(K)` (`WeilGm.exists_kummer_coboundary`).
- `mem_range_norm_of_coboundary`: for `[E : F] = 2`, if `ε` is `σ ↦ y⁻¹ σ(y)`, then
  `a ∈ N(E^×)` (`WeilGm.mem_range_norm_of_kummer_coboundary`).
