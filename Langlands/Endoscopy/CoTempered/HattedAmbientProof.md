# Proof of the ambient comparison inputs from a hatted family

The module `Langlands.Endoscopy.CoTempered.HattedAmbientProof` proves
`MixedAmbientFamily.HattedAmbientStatement` as the theorem
`MixedAmbientFamily.hattedAmbient`. The statement and its supporting definitions are in
`Langlands.Endoscopy.CoTempered.MixedAmbientFamily`.

## Source

AGIKMS (arXiv:2410.13504v3), §7.6 case (c). The comparison of Lemma 4.4.4 for the ambient
parameters `(y, x)` uses the signs `β` of Proposition 4.5.2 and Corollary 4.5.3, for the
hatted parameter at `0` and for the hatted parameter without its GL block at `s₁`. The
proof below only assembles Library results. It follows the construction of these factor
inputs, not a particular argument of the paper.

## Proof

Fix the data of the statement: local inputs `L`, an expansion `E`, Weil models `τ`, a
hatted family `Y₀` of `E.A`, and the hypotheses on degrees, GL matchings, key data and row
data at the other labels.

1. The mixed member `Y₀.X Y₀.k.castSucc` has the shape `MixedOperators.Shape`, by
   `MixedAmbientFamily.shape` from `MixedBlockShapeStatement` and the hypotheses on `τ`.
   All members of `Y₀` have positive degree; this is the second conjunct of
   `MixedMarkedSplit.Hatted`.
2. `exists_rowPair_whole` gives a row pair of `Y₀.X` from `(J.choice y 0).pos.key` to
   `(J.choice x (L.move 0)).pos.key`. It uses `ArthurRowStatement`,
   `MixedOrdinarySwapStatement`, the shape, the degree hypothesis at `0` and the two GL
   matchings at `0`. `exists_rowPair_plus` gives the row pair of `Y₀.X` without its last
   member at `L.s₁` in the same way.
3. `LocalInputs.exists_rowsAt`, with the key data hypotheses, turns these row pairs into
   row data `r₀` at `0` and `r₁` at `L.s₁`. Their families are `Y₀.X` and `Y₀.X` without its
   last member (`HEq`). Every family with the total character of `Y₀.X` has the total
   character of the family of `r₀`, and likewise for `Y₀.X` without its last member and
   `r₁`.
4. The inputs are `L.toAmbient E (L.glue r₀ r₁ other) whole plus`. By `glue_zero` and
   `glue_s₁`, the glued row data are `r₀` at `0` and `r₁` at `L.s₁`; `glue_s₁` uses
   `s₁ ≠ 0`, which follows from `LocalInputs.component_ne_zero`.
   - `whole`: for every hatted `Y`, `SameTrace Y₀.X Y.X` by
     `MixedComponentScalarInputs.sameTrace_hatted` (from `HattedTraceStatement`, with
     `SameTrace Y₀.X Y₀.X` by reflexivity), hence `SameTrace (r₀.family) Y.X`.
   - `plus`: the same with the last member removed, by
     `MixedComponentScalarInputs.sameTrace_hatted_castSucc`.
5. The identification and the duality of `toAmbient` are `L.move` and `L.Jd` by definition.
   The families at `0` and `L.s₁` are `Y₀.X` and `Y₀.X` without its last member, by
   `glue_zero`, `glue_s₁` and step 3.
