# The `a`-data step of Theorem 3.7.A for `Weil.IsQuasiSplitTransferData` (reduction)

Module `Langlands.Endoscopy.TransferFactor.WeilADataChangeReduction`.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), Lemma 3.2.C (p. 23), Lemma 3.3.C (p. 24), and the proof of Theorem 3.7.A (pp. 28–29).

The module proves `Weil.DeltaZeroADataChangeReductionStatement` (module
[`WeilRelativeSteps`](WeilRelativeSteps.md)) as the theorem `Weil.deltaZeroADataChangeReduction`:

`Weil.DeltaIADataChangeStatement → Weil.DeltaZeroADataChangeStatement`.

For quasi-split `G`, data satisfying `Weil.IsQuasiSplitTransferData` and strongly regular `γ_G`,
suppose the choices `c` and `{ c with aData := aData }` are both admissible for `(γ_H, γ_G)`.
The conclusion says they have the same `deltaZero`.

The proof is the proof of `deltaZeroADataChangeReduction` (module
[`ADataChangeReduction`](ADataChangeReduction.md)), which proves the same implication for
`IsQuasiSplitTransferData`, and it uses the lemmas of that module. That proof never uses the
fixed data. The proof here passes the hypothesis `Weil.IsQuasiSplitTransferData` on to the
hypothesis `Weil.DeltaIADataChangeStatement` and uses no field of the structure.

## Proof

The factor `deltaZero` is the product `Δ_I Δ_II Δ_III₁ Δ_III₂ Δ_IV`
(`Langlands.Endoscopy.TransferFactor.Relative`). Let `X` be the `aDataChangeFactor` of the roots
`R = rootFinset K c.inclusion`, the roots `RH = rootFinsetFrom K c.inclusion c.inclusionH
c.embedding` from `H`, the χ-data `c.chi` and the two `a`-data. This is `∏ χ_α(b_α)` with
`b_α = aData_α / c.aData_α`, over representatives `α` of the symmetric Galois orbits of `R \ RH`.
The five terms change as follows.

* `Δ_I` for `aData` is `Δ_I` for `c.aData` times `X`. This is the hypothesis
  `Weil.DeltaIADataChangeStatement` (LS Lemma 3.2.C with the computation of Lemma 3.2.D).
* `Δ_II` for `aData` is `Δ_II` for `c.aData` times `X⁻¹`, by `deltaII_aDataChange` (LS Lemma
  3.3.C). It is applied at the point `pointValues F K c.torus (pointImage c.embedding c.point)`,
  which is rational by `isRationalPoint_pointValues`. The `a`-data and χ-data conditions come from
  the two admissible choices (fields `aDatum`, `chiDatum` of `IsQuasiSplitChoice`).
* `Δ_III₁`, `Δ_III₂` and `Δ_IV` do not involve the `a`-data. They are equal for the two choices
  by definition.

So the two products agree, since `X · X⁻¹ = 1`.

The hypotheses of `deltaII_aDataChange` on `R \ RH` come from the choice `c`:

* `R` is the range of the roots of the root datum `c.rootDatum` (field `rootDatum` of
  `IsQuasiSplitChoice`, through `IsRootDatumOf`). So the root set is finite, and it is stable
  under negation (`RootPairing.neg_mem_range_root_iff`).
* `RH` is the range of the roots of `c.rootDatumH` (field `rootsH`). So it is stable under
  negation.
* `R` is Galois-stable by `mem_roots_galois_iff`, and `RH` by `rootFinsetFrom_galois`. Hence
  so is `R \ RH`: if `σα ∈ RH` then `α = σ⁻¹(σα) ∈ RH`.

The theorem uses the axioms `propext`, `Classical.choice` and `Quot.sound`.
