# Theorem 3.7.A of Langlands–Shelstad from its steps, with a Weil-type group

Module `Langlands.Endoscopy.TransferFactor.WeilRelativeStepsReduction`.

The theorem `Weil.deltaZeroIndependenceReduction` proves
`Weil.DeltaZeroIndependenceReductionStatement` (module
[`WeilRelativeSteps`](WeilRelativeSteps.md)). Assume the four steps of the proof of
Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
Theorem 3.7.A, for the data of `Weil.IsQuasiSplitTransferData`: transport, change of `s_T`
and the Γ-splittings, change of a-data, change of χ-data. Then
`Weil.DeltaZeroIndependenceStatement` holds (module
[`WeilRelativeStatements`](WeilRelativeStatements.md)).

## Proof

The proof is that of `deltaZeroIndependenceReduction` in
[`RelativeStepsReduction`](RelativeStepsReduction.md), word for word. It uses the lemmas
`pairingRootFinset_eq_of_range_eq`, `map_mul_inv_mul_eq` and `map_mul_eq_map_mul_mul` of that
module, and `exists_isDeltaIValue`. The hypothesis on the fixed data only passes to the four
steps; the proof uses none of its fields. In outline, for admissible choices `c` and `c'`:

1. The transport step gives admissible choices `c₀` on the embedding data of `c'` with
   `deltaZero c = deltaZero c₀`.
2. The choice `c₁` takes the a-data of `c'` and the rest from `c₀`. It is admissible: its Δ_I
   witness comes from `exists_isDeltaIValue`, and its other fields from `c₀`. The a-data step
   gives `deltaZero c₀ = deltaZero c₁`.
3. The choice `c₂` takes the a-data and χ-data of `c'` and the rest from `c₀`. Its Δ_III₂ witness
   is built from that of `c₀`. The χ-data cochains `r_p` for `G` and for `H` are replaced by those
   of the χ-data of `c'`, and the cocycle `a` of LS §3.5 is changed to match, by
   `map_mul_inv_mul_eq` and `map_mul_eq_map_mul_mul`. The χ-data step gives
   `deltaZero c₁ = deltaZero c₂`.
4. `c₂` and `c'` differ only in `s_T`, the root data with their bases, the embedding of the dual
   torus and the root homomorphisms. The splitting step gives `deltaZero c₂ = deltaZero c'`.

The four equalities give `deltaZero c = deltaZero c'`.
