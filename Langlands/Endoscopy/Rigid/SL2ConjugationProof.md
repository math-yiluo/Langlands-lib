# Conjugation by `GL₂` or `D^×` changes (5.1) for `SL₂` by the quadratic character

Module: `Langlands.Endoscopy.Rigid.SL2ConjugationProof`.

The theorem `Langlands.Endoscopy.Rigid.SL2.sl2RigidConjugation` proves
`Langlands.Endoscopy.Rigid.SL2.SL2RigidConjugationStatement` of
`Langlands/Endoscopy/Rigid/SL2FactorStatement.lean`. Let `t = (ψ, z)` be a rigid inner twist of
`G ≅ SL₂`, `x ∈ G'(K)` with `x⁻¹ σ(x)` central for all `σ ∈ Γ = Gal(K/F)`, `a ∈ F^×` and
`r ∈ K` with `r² = a` and `σ(x) = x ↔ σ(r) = r`, and `δ', δ'₂ ∈ G'(F)` with `δ'₂ = x δ' x⁻¹`
in `G'(K)`. Then for every value `v` of the factor (5.1) at `(γ, δ')`, `η(a) · v` is a value at
`(γ, δ'₂)`, where `η(a) = 1` if `a ∈ N(E^×)` and `-1` otherwise. The factor is that of
T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.3
(source id `kaletha-rigid-inner-forms-2016`), and `η` is the character `κ` of J.-P. Labesse and
R. P. Langlands, *L-indistinguishability for SL(2)*, Canad. J. Math. 31 (1979), §2 and §4
(source id `labesse-langlands-1979-l-indistinguishability-sl2`).

The proof uses the modules `Langlands.Endoscopy.Rigid.SL2ConjugationReduction` (the conjugated
terms and the Kummer cocycle), `Langlands.GroupScheme.Torus.NormOneTensorUnits` (Kummer
classes in `E¹`), `Langlands.Endoscopy.Rigid.SL2PairingLifts` and
`Langlands.Endoscopy.Rigid.SL2PairingRefinement` (the lattice of `E¹` and the value of `ṡ_S`).

## Proof

Write `v = a' · b` with `IsRigidFactorTerms … δ' a' b` (`IsRigidFactorValue`), where `b` is the
pairing term.

1. **Conjugated terms.** `isLocallyConstant_smul_of_stabilizer` turns `σ(x) = x ↔ σ(r) = r`
   into local constancy of `σ ↦ σ(x)`. Then `isRigidFactorTerms_conj` (with the additivity
   `hι.additive` of `ι`) gives the data `δ`, `S`, `κ`, `ṡ_S`, … of the terms at `δ'` and
   `IsRigidFactorTerms … δ'₂ a' (b · P)`, where `P = ⟨[ε], ṡ_S⟩` is the pairing
   (`torusPairing`) of the class of the cocycle `ε = conjRigidCocycle`,
   `ε(w) = κ⁻¹(ψ⁻¹(x⁻¹ σ(x)))` for `σ` the image of `w ∈ W` in `Γ`. It remains to show
   `P = η(a)`, since then `η(a) · (a' · b) = a' · (b · P)`.
2. **`S ≅ E¹`.** `H ≅ E¹` is a torus (`WeilGm.normOne_isTorus_of_finite_separable`), so the
   maximal torus `iH : T_H → H` is an isomorphism (`IsMaximalTorus.isIso_of_torus`); `f` is an
   isomorphism by the terms. Composing `f⁻¹`, `iH` and `H ≅ E¹` gives `e : S ≅ E¹`.
3. **The Kummer cocycle.** On `Γ`, `σ ↦ conjTorusValue σ` is a cocycle
   (`conjTorusValue_mul`) with values of square `1` (`conjTorusValue_sq`, from `G ≅ SL₂`), and
   it is `1` exactly when `σ(x) = x` (`conjTorusValue_eq_one_iff`), that is when `σ(r) = r`.
   `r ≠ 0` because `a ≠ 0`, so `ρ = r` is a unit with `ρ² = a`.
4. **`a` a norm.** `exists_coboundary_of_mem_range_norm` writes the cocycle as
   `σ ↦ y⁻¹ σ(y)`, so `[ε] = 1` (`conjRigidCocycle_mk_eq_one_iff`) and `P = 1`
   (`torusPairing_one`).
5. **`a` not a norm.** Then `k = [ε] ≠ 1`, since otherwise `mem_range_norm_of_coboundary`
   (through `conjRigidCocycle_mk_eq_one_iff`) would make `a` a norm.
   - Choose `ȳ ∈ Ȳ = X_*(S̄)` whose class in `Ȳ / I X_*(S)` is `ι⁻¹(k)`
     (`Submodule.mkQ_surjective`).
   - The restriction of `ε` to `u` is trivial (`restrictCocycle W ε = 1`): for `w ∈ u` the image
     of `w` in `Γ` is `1` (`W.proj_incl`). So `ȳ = q_*(d)` for some `d ∈ X_*(S)`
     (`exists_latticeMap_eq_of_restrictCocycle_eq_one`).
   - `s ≠ 1` for the elliptic datum of `E/F` (`quadraticDatum_s_ne_one`), so the image of `ṡ`
     in `Z(Ĥ)` is nontrivial (`IsRefinedEndoscopicDatum.centerImage_ne_one`), and `ṡ_S` is
     nontrivial on the image of `X_*(S)` (`exists_sS_latticeMap_ne_one`).
   - `Gal(K/τ(E))` has index `2` (`quadraticSubgroup_index`), so some `σ₀` lies outside it, and
     `σ₀` acts by `-1` on `X_*(S)` (`normOne_torusAction`).
   - `sS_latticeMap_eq_neg_one_zpow` with the coordinate `normOneCoordinate : X_*(S) ≃ ℤ`
     gives `P = ⟨ι(q_*(d)), ṡ_S⟩ = (-1)^{c(d)}`, `c = normOneCoordinate`.
   - If `c(d)` were even, `d = 2d'`, and `q_*(2d') ∈ I X_*(S)`
     (`latticeMap_two_smul_mem_augmentationImage`, using `σ₀`), so `ι⁻¹(k) = 0` and
     `k = ι(0) = 1` (`torusFamily_zero`), a contradiction. Hence `c(d)` is odd and `P = -1`.

## Hypotheses used

The proof does not use `IsLocalInvariant F K inv`, `W.IsCanonical inv`, or
`Nat.card (pointSubgroup K XG.z) = 2`. From `IsKalethaTorusFamily` it uses the additivity of
`ι` and what `exists_latticeMap_eq_of_restrictCocycle_eq_one` uses.
