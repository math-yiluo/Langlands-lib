# The change of χ-data: `Δ_II`, `Δ_III₂` (Langlands–Shelstad Lemmas 3.3.D, 3.5.A) and the reduction

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), (2.6.3), §3.3, Lemma 3.3.D (p. 25), §3.5, Lemma 3.5.A (p. 27), and the proof of
Theorem 3.7.A (p. 28).

The module `Langlands.Endoscopy.TransferFactor.ChiDataChangeReduction` proves Lemma 3.3.D for the
factor `deltaII` of `Langlands.Endoscopy.TransferFactor.Toral`, and evaluates the pairing of the
orbit cochains of `χ'/χ` with `γ` by the field `orbit` of `IsTorusCorrespondence`. From these and
the module `Langlands.Endoscopy.TransferFactor.ChiDataCochain`, it proves
`DeltaZeroChiDataChangeReductionStatement` (module
`Langlands.Endoscopy.TransferFactor.ChiDataChange`) as the theorem
`deltaZeroChiDataChangeReduction`.

## Lemmas on two χ-data (section `Toral`)

These lemmas are for a representation `ρ` of `Aut(K/F)` on a lattice `X`, `a`-data `a`
(`IsADatum`), χ-data `χ`, `χ'` (`IsChiDatum`) for a finite set `R`, and a rational point `γ`
(`IsRationalPoint`).

* `chiDatum_div_galois`, `chiDatum_div_neg`, `chiDatum_div_inv`: on `F_α^×`,
  `(χ'/χ)_{σα}(σx) = (χ'/χ)_α(x)`, `(χ'/χ)_{-α} = (χ'/χ)_α⁻¹` and
  `(χ'/χ)_α(x⁻¹) = (χ'/χ)_α(x)⁻¹`.
* `chiValue_div_rootArgument_galois`: the term `(χ'/χ)_α((α(γ) - 1)/a_α)` is constant on Galois
  orbits.
* `rootArgumentUnit a γ α` is the unit `d = (α(γ) - 1)/a_α` of the proof of LS Lemma 3.5.A, and
  `1` when `α(γ) = 1`. It lies in `F_α^×` (`rootArgumentUnit_mem`) and is Galois equivariant
  (`rootArgumentUnit_galois`). `rootValue_eq_div_rootArgumentUnit`: if `τα = -α`, then
  `α(γ) = d/τ(d)`; when `α(γ) = 1` both sides are `1`.
* `chiChangeValue ρ a ζ γ α` is the factor at `α` of LS Lemma 3.5.A: `ζ_α(d)` with
  `d = rootArgumentUnit a γ α` when the Galois orbit of `α` is symmetric (`IsSymmetric`), and
  `ζ_α(α(γ))` when it is asymmetric. For `ζ = χ'/χ` it is constant on Galois orbits
  (`chiChangeValue_galois`), invariant under `α ↦ -α` (`chiChangeValue_neg`), and so constant on
  the pairs of orbits `±O` (`chiChangeValue_of_isPMConj`).
* `chiChangeValue_eq` (LS Lemma 3.3.D for one pair of orbits): if `α(γ) ≠ 1`, then
  `chiChangeValue` for `χ'/χ` at `α` is the term `(χ'/χ)_α((α(γ) - 1)/a_α)` of `O` alone if `O`
  is symmetric, and the product of the terms of `O` and `-O` otherwise
  (`chiValue_div_mul_neg`).
* `prod_orbits_eq_prod_chiChoice`: let `Λ` be choices of LS §2.5 for `R` (`IsChiChoice`, one
  element of each pair of orbits `±O`), with `RH` stable under Galois and negation, `R \ RH`
  stable under negation, and the Galois orbits in `X` equal to the `W`-orbits through
  `q : W → Aut(K/F)` (hypothesis `hq`: for all `σ` and `β` there is `w` with `q(w) β = σ β`). For
  `t` constant on the Galois orbits of `R \ RH`, the product of `t(O.out)` over the orbits `O` of `R \ RH` is the product over the
  `α ∈ Λ` outside `RH` of `t(α)` (symmetric orbit) or `t(α) t(-α)` (asymmetric orbit). The proof
  writes the orbits of `R \ RH` as the disjoint union over these `α` of `{O_α, O_{-α}}`
  (`Finset.prod_biUnion`), a set with one element if `O_α` is symmetric and two otherwise.
* `deltaII_chiChange` (LS Lemma 3.3.D): with `R` and `RH` stable under negation, `RH` Galois
  stable, the hypothesis `hq` above, and `α(γ) ≠ 1` for every `α ∈ R \ RH`,

  `deltaII ρ R RH a χ' γ = deltaII ρ R RH a χ γ · ∏_{α ∈ Λ, α ∉ RH} chiChangeValue ρ a (χ'/χ) γ α`.

  The proof combines `deltaII_eq_mul_div`, `prod_orbits_eq_prod_chiChoice` and
  `chiChangeValue_eq`.
* `deltaII_eq_zero`: if `α(γ) = 1` for some `α ∈ R \ RH`, then `Δ_II = 0` for any χ-data, since
  the term of the orbit of `α` is `chiValue` at `0`.

## `IsTorusCorrespondence.pair_orbitCochain_div`

This is the evaluation in the proof of LS Lemma 3.5.A. Let `χ`, `χ'` be χ-data for the roots `R`
of a torus `T` with Weil forms `χw`, `χw'` (`χw_α = χ_α ∘ art` on `W_{+α}`) that are Weil-side
χ-data (`IsWeilChiDatum`), and let `a` be `a`-data. For `α ∈ R` with transversals `S` and
`{v₀, v₁}` as in `orbitCochain_isDualCocycle`, and `γ ∈ T(F)`,

`pair T (orbitCochain (χw'/χw) α S v₀ v₁) γ = chiChangeValue (χ'/χ) γ α`.

The orbit cochain is a 1-cocycle by `orbitCochain_isDualCocycle` and `isChiQuotientAt_div`, so
the field `orbit` of `IsTorusCorrespondence` applies to it with the character
`ζ_α = χ'_α/χ_α` of `F_α^×` (`chiDatum_div_map_mul`). For an asymmetric `α` it gives
`ζ_α(α(γ))`. For a symmetric `α` it gives `ζ_α(d)`: `ζ_α` is trivial on `F_{±α}^×`
(`chiDatum_div_eq_one`), and `d = rootArgumentUnit a γ α` lies in `F_α^×` with
`α(γ) = d/τ(d)` (`rootValue_eq_div_rootArgumentUnit`).

## `deltaZeroChiDataChangeReduction`

This theorem proves `DeltaZeroChiDataChangeReductionStatement`. Let `c` and
`c' = { c with chi := chi, weilChi := weilChi }` be admissible choices, and write
`R = rootFinset K c.inclusion` for the roots of `T = c.torus`,
`RH = rootFinsetFrom K c.inclusion c.inclusionH c.embedding` for the roots from `H`, and `γ` for
the point `pointValues F K c.torus c.image`, which is rational. The factor `deltaZero` is the
product `Δ_I Δ_II Δ_III₁ Δ_III₂ Δ_IV`. Of its terms, `Δ_I`, `Δ_III₁` and `Δ_IV` do not involve the
χ-data, so they agree for the two choices by definition.

**`Δ_III₂`.** The admissibility of `c` gives a cocycle `a` for `c.weilChi` with
`Δ_III₂(c) = ⟨a, γ⟩` (`isDeltaIIITwoValue_deltaIIITwo`). By the first part of the hypothesis
`DeltaIIITwoChoiceCocycleClassStatement`, `a` is a 1-cocycle; the second part is not used. By
`IsDeltaIIITwoCocycle.chiChange`, `z_H · a · z_G⁻¹` is a cocycle for `weilChi`, where `z_G` and
`z_H` are the products of the orbit cochains of `weilChi/c.weilChi` over the choices `Λ` for `R`
and `ΛH` for `RH`. The Weil forms `weilChi` are Weil-side χ-data for both root sets by the
admissibility of `c'`. So the hypothesis `DeltaIIITwoChoiceValueEqStatement`, applied to `c'`,
gives `Δ_III₂(c') = ⟨z_H · a · z_G⁻¹, γ⟩`. The orbit cochains are 1-cocycles
(`orbitCochain_isDualCocycle`, `isChiQuotientAt_div`), so `IsTorusPairing.map_mul`,
`IsTorusPairing.map_inv` and `IsTorusPairing.map_prod` give

`Δ_III₂(c') = ⟨z_H, γ⟩ · ⟨a, γ⟩ · ⟨z_G, γ⟩⁻¹`.

Let `V = chiChangeValue (chi/c.chi) γ`. By `IsTorusCorrespondence.pair_orbitCochain_div`,
`⟨z_G, γ⟩ = ∏_{α ∈ Λ} V(α)` and `⟨z_H, γ⟩ = ∏_{α ∈ ΛH} V(α)`. Since `V` is constant on the pairs of
orbits (`chiChangeValue_of_isPMConj`), `IsChiChoice.prod_filter_mem_eq` gives
`∏_{α ∈ ΛH} V(α) = ∏_{α ∈ Λ, α ∈ RH} V(α)`. Hence `Δ_III₂(c') = Δ_III₂(c) · U⁻¹` with
`U = ∏_{α ∈ Λ, α ∉ RH} V(α)`. This is LS Lemma 3.5.A.

**`Δ_II`.** If `α(γ) = 1` for some `α ∈ R \ RH`, then `Δ_II` is `0` for both choices
(`deltaII_eq_zero`), and so is `deltaZero`. Otherwise `Δ_II(c') = Δ_II(c) · U` by
`deltaII_chiChange` (LS Lemma 3.3.D), and the factors `U` and `U⁻¹` cancel.

The hypotheses on the root sets come from the choice `c`, as in
`Langlands.Endoscopy.TransferFactor.ADataChangeReduction`: `R` is the range of the roots of
`c.rootDatum` and `RH` that of `c.rootDatumH`, so `pairingRootFinset c.rootDatum = R`,
`pairingRootFinset c.rootDatumH = RH`, both are stable under negation, and both are Galois
stable (`mem_roots_galois_iff`, `rootFinsetFrom_galois`). The hypothesis `hq` is
`Langlands.GroupScheme.characterLattice.exists_galoisRepresentation_eq_of_denseRange` (module
`Langlands.GroupScheme.Torus.CharacterGaloisOpenStabilizer`) for the torus `c.torus`
(`IsTorus` is the first part of `c.isMaximal`): the stabilizers of characters of a torus are open
in the Krull topology on `Aut(K/F)`, so a homomorphism `W → Aut(K/F)` with dense range has the
same orbits on `X^*(T_K)` as `Aut(K/F)`. The dense range comes from the field `surjective` of
`IsQuasiSplitTransferData` (`Function.Surjective.denseRange`); this is the only use of that
field.

The proof departs from LS in three ways:

1. The case `α(γ) = 1` for a root outside `H` is treated separately. The hypothesis
   `IsStronglyRegularPoint` on `γ_G` is not used to exclude it.
2. The products run over the representatives `Λ` of the pairs of orbits that the χ-data embedding
   provides, not over the orbits themselves.
3. The pairing of `T̂`-valued cochains with `γ` is used only through `IsTorusPairing` and the
   field `orbit` of `IsTorusCorrespondence`, both for the torus `c.torus`.
