# The transport step of Langlands–Shelstad Theorem 3.7.A, Weil-type group: the reduction

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), Theorem 3.7.A and its proof (pp. 28–29).

The module `Langlands.Endoscopy.TransferFactor.WeilTransportReduction` proves
`Weil.DeltaZeroTransportReductionStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`) as the theorem
`Weil.deltaZeroTransportReduction`. Given the six hypotheses of that statement
(`Weil.ChoiceCentralizerLeTorusStatement`, `Weil.DeltaIChoiceValueEqStatement`,
`Weil.DeltaIIITwoChoiceValueEqStatement`, `Weil.EndoscopicCentralizerLeTorusStatement`,
`Weil.DeltaZeroTorusTransportStatement`, `Weil.DeltaZeroAlongTransportStatement`), it derives
`Weil.DeltaZeroTransportStatement`. The fixed data satisfy `Weil.IsQuasiSplitTransferData`
(module `Langlands.Endoscopy.TransferFactor.WeilRelativeStatements`); the proof uses them only by
passing them to the hypotheses. In the steps below, each statement named is the `Weil` statement of
that name.

## The proof of `Weil.deltaZeroTransportReduction`

Fix the data, strongly regular `γ_G` and two admissible choices `c`, `c'` for `(γ_H, γ_G)`.

1. **Conjugating elements.** Admissibility of `c` (field `deltaIIIOne` of `IsQuasiSplitChoice`)
   gives a value `v₃` of `Δ_III₁` (`IsDeltaIIIOneValue`). Its definition contains an element
   `h ∈ G_sc(K)` with `h γ_G h⁻¹ = γ_T`. The same field of `c'` gives `h'` with
   `h' γ_G h'⁻¹ = γ_{T'}`.
2. **Centralizers.** `ChoiceCentralizerLeTorusStatement`, applied to `c` and to `c'`, gives the
   centralizer conditions on `T` and `T'`. `EndoscopicCentralizerLeTorusStatement` gives them on
   `T_H` and `T'_H`.
3. **Isomorphisms.** `DeltaZeroTorusTransportStatement`, applied to these conditions and to
   `h`, `h'`, gives `φ : T ≅ T'`, `φ_sc : T_sc ≅ T'_sc` and `ψ : T_H ≅ T'_H` satisfying
   `IsChoiceTransport`.
4. **Transported choices.** `DeltaZeroAlongTransportStatement`, applied along `φ`, `φ_sc`, `ψ`,
   gives `a`-data, χ-data, `s_T`, root data with bases, an embedding `T̂ → Ĝ` and root
   homomorphisms for the embedding data of `c'`. Call `c''` the choices `c'` with these fields.
   They are admissible, give the `Δ_II` and `Δ_IV` of `c`, and satisfy the relations between the
   values of `Δ_I · Δ_III₁` and of `Δ_III₂`. These fields are the witnesses of the existential
   conclusion.
5. **Values.** Admissibility of `c` gives a value `v₁` of `Δ_I` and a value `w` of `Δ_III₂`.
   The transport gives values `v₁'` of `Δ_I` and `v₃'` of `Δ_III₁` for `c''` with
   `v₁' v₃' = v₁ v₃`, and says that `w` is a value of `Δ_III₂` for `c''`.
6. **Uniqueness.** `DeltaIChoiceValueEqStatement` turns `v₁` and `v₁'` into the chosen terms
   `deltaI` for `c` and `c''`. `DeltaIIITwoChoiceValueEqStatement` does the same for `w` and
   `deltaIIITwo`, for both choices. The Library theorem `deltaIIIOneValueEq` (module
   `Langlands.Endoscopy.TransferFactor.InvariantUniquenessProof`) does it for `v₃`, `v₃'` and
   `deltaIIIOne`, using the centralizer conditions of step 2. The choice of
   `deltaIIIOne` is passed explicitly as `choiceWithTorus a₀ c.inclusion c.isMaximal`.
7. **Conclusion.** Unfolding `deltaZero` and rewriting the factors by these equalities and the
   equalities of `Δ_II` and `Δ_IV` leaves the identity
   `v₁' · Δ_II · v₃' · w · Δ_IV = v₁ · Δ_II · v₃ · w · Δ_IV` in `ℂ`. It follows from
   `v₁' v₃' = v₁ v₃` by `linear_combination`.

This is LS's argument in the proof of Theorem 3.7.A: all data of `c` are transported to the
embedding data of `c'`, and each factor is unchanged. The uniqueness steps are needed only because
the Library's `deltaZero` is built from functions that pick values by `Exists.choose`.
