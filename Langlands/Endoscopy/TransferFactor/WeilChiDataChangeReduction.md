# The χ-data step of Theorem 3.7.A for `Weil.IsQuasiSplitTransferData`

Module `Langlands.Endoscopy.TransferFactor.WeilChiDataChangeReduction`.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), Lemma 3.3.D (p. 25), Lemma 3.5.A (p. 27) with (2.6.3), and the proof of Theorem 3.7.A
(pp. 28–29).

The module proves `Weil.DeltaZeroChiDataChangeReductionStatement` (module
[`WeilRelativeSteps`](WeilRelativeSteps.md)):

`Weil.DeltaIIITwoChoiceValueEqStatement → Weil.DeltaIIITwoChoiceCocycleClassStatement →
Weil.DeltaZeroChiDataChangeStatement`.

For quasi-split `G`, data satisfying `Weil.IsQuasiSplitTransferData` and strongly regular `γ_G`,
if the choices `c` and `c' = { c with chi := chi, weilChi := weilChi }` are both admissible for
`(γ_H, γ_G)`, the conclusion says they have the same `deltaZero`.

The proof is the proof of `deltaZeroChiDataChangeReduction` (module
[`ChiDataChangeReduction`](ChiDataChangeReduction.md)), which proves the same implication for
`IsQuasiSplitTransferData`. It uses the same lemmas. Only the two places where that proof uses the
fixed data change.

- The pairing of orbit cochains with `γ` is evaluated by the field `orbit` of
  `Toral.IsTorusCorrespondence` (the field `correspondence` of `Weil.IsQuasiSplitTransferData`).
  That field applies only to tori, and is used at the torus `c.torus`, which is a torus by the
  first part of `c.isMaximal`.
- The Galois orbits on the characters of `c.torus` are `W`-orbits by
  `Langlands.GroupScheme.characterLattice.exists_galoisRepresentation_eq_of_denseRange`
  (module `Langlands.GroupScheme.Torus.CharacterGaloisOpenStabilizer`) applied to the field
  `denseRange`, where the earlier proof applied it to `Function.Surjective.denseRange` of the
  field `surjective`.

The proof also passes the hypothesis `Weil.IsQuasiSplitTransferData` on to the two hypotheses of
the statement. Apart from that it uses no other field of the structure. In particular it does not
use `continuous`, `topologicalGroup`, `reductive`, `reductiveH`, `rational`, `dualG` or `dualH`.

## `Toral.IsTorusCorrespondence.pair_orbitCochain_div`

This is `IsTorusCorrespondence.pair_orbitCochain_div` of `ChiDataChangeReduction` for
`Toral.IsTorusCorrespondence`, with the extra hypothesis `hT : IsTorus T.toGrp` that the field
`orbit` of that structure requires. Let `χ, χ'` be χ-data for a set `R` of characters of a torus
`T`, with Weil forms `χw`, `χw'` (`χw_α = χ_α ∘ art` on `W_{+α}`) that are Weil-side χ-data
(`IsWeilChiDatum`). Let `a` be `a`-data. For `α ∈ R` with transversals `S` and `{v₀, v₁}` as in
`orbitCochain_isDualCocycle`, and for `γ ∈ T(F)`, it says

`pair T (orbitCochain (χw'/χw) α S v₀ v₁) γ = chiChangeValue (χ'/χ) γ α`.

The orbit cochain is a 1-cocycle by `orbitCochain_isDualCocycle` and `isChiQuotientAt_div`, so the
field `orbit` applies to it with the character `ζ_α = χ'_α/χ_α` of `F_α^×`
(`chiDatum_div_map_mul`). For an asymmetric `α` it gives `ζ_α(α(γ))`. For a symmetric `α` it gives
`ζ_α(d)`. There `ζ_α` is trivial on `F_{±α}^×` (`chiDatum_div_eq_one`), and
`d = rootArgumentUnit a γ α` lies in `F_α^×` with `α(γ) = d/τ(d)`
(`rootValue_eq_div_rootArgumentUnit`).

## `Weil.deltaZeroChiDataChangeReduction`

Write `R` and `RH` for the roots of `T = c.torus` and those from `H`, and `γ` for the rational
point `pointValues F K c.torus c.image`. The factor `deltaZero` is
`Δ_I Δ_II Δ_III₁ Δ_III₂ Δ_IV`. Each term changes as follows.

- **`Δ_I`, `Δ_III₁`, `Δ_IV`.** These do not involve the χ-data. They are equal for the two choices
  by definition.
- **`Δ_III₂`** (LS Lemma 3.5.A with (2.6.3)). The admissibility of `c` gives a cocycle `a` with
  `Δ_III₂(c) = ⟨a, γ⟩` (`isDeltaIIITwoValue_deltaIIITwo`). `a` is a 1-cocycle by the first part of
  `Weil.DeltaIIITwoChoiceCocycleClassStatement`; the second part is not used. By
  `IsDeltaIIITwoCocycle.chiChange`, `z_H · a · z_G⁻¹` is a cocycle for `weilChi`. Here `z_G` and
  `z_H` are the products of the orbit cochains of `weilChi/c.weilChi` over the choices `Λ` for `R`
  and `ΛH` for `RH`. So `Weil.DeltaIIITwoChoiceValueEqStatement` at `c'` gives
  `Δ_III₂(c') = ⟨z_H, γ⟩ · ⟨a, γ⟩ · ⟨z_G, γ⟩⁻¹`, by `IsTorusPairing.map_mul`, `map_inv` and
  `map_prod`. By `Toral.IsTorusCorrespondence.pair_orbitCochain_div` and
  `IsChiChoice.prod_filter_mem_eq`, this is `Δ_III₂(c) · U⁻¹`. Here
  `U = ∏_{α ∈ Λ, α ∉ RH} V(α)` with `V = chiChangeValue (chi/c.chi) γ`.
- **`Δ_II`** (LS Lemma 3.3.D). If `α(γ) = 1` for some `α ∈ R \ RH`, then `Δ_II` is `0` for both
  choices (`deltaII_eq_zero`), and so is `deltaZero`. Otherwise `Δ_II(c') = Δ_II(c) · U` by
  `deltaII_chiChange`, and `U` and `U⁻¹` cancel. The orbit hypothesis of `deltaII_chiChange` is
  `exists_galoisRepresentation_eq_of_denseRange` for `c.torus` and the field `denseRange`.

The departures from LS are those listed in [`ChiDataChangeReduction`](ChiDataChangeReduction.md).
The case `α(γ) = 1` for a root outside `H` is treated separately. The products run over the
representatives `Λ` of the pairs of orbits. The pairing with `γ` is used only through
`IsTorusPairing` and the field `orbit`, both at `c.torus`.
