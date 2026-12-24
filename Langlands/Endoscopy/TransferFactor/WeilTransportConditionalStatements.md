# Langlands–Shelstad Theorem 3.7.A, transport step, Weil-type group: conditional statements

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), Theorem 3.7.A and its proof (pp. 28–29), with Lemmas 3.2.B (p. 22) and 3.4.A (p. 26),
§2.6 and §3.5.

The module `Langlands.Endoscopy.TransferFactor.WeilTransportConditionalStatements` states three
propositions, in the namespace `Langlands.Endoscopy.TransferFactor.Weil`, and proves none of them.
The fixed data are those of `Weil.IsQuasiSplitTransferData` (module
`Langlands.Endoscopy.TransferFactor.WeilRelativeStatements`), and the statements referred to are
the `Weil` statements of the module `Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`.

## `Weil.DeltaIDeltaIIIOneTransportStatement`

The hypotheses are those of `Weil.DeltaZeroAlongTransportStatement`. They are: data satisfying
`Weil.IsQuasiSplitTransferData`, a strongly regular `γ_G`, admissible choices `c` and `c'` for
`(γ_H, γ_G)` with the centralizer conditions, elements `h, h' ∈ G_sc(K)`, and isomorphisms
`φ : T ≅ T'`, `φ_sc : T_sc ≅ T'_sc` and `ψ : T_H ≅ T'_H` over `F` satisfying `IsChoiceTransport`.
The `a`-data of `c` are carried to the torus `T'` of `c'` by `α' ↦ a_{α' ∘ φ_K}`. Here `α'` is a
character of `T'_K`, so `α' ∘ φ_K` is a character of `T_K`; in Lean this is
`fun α => c.aData ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α)`. The point
`s_T` of `T̂ = Hom(X_*(T_K), ℂ^×)` is carried to `s_T ∘ (ν' ↦ ν' ∘ φ_K⁻¹)`, that is
`c.sT.comp (cocharacterMap F K φ.inv).toMultiplicative`.

The conclusion: for every value `v₁` of `Δ_I` (`IsDeltaIValue`) and every value `v₃` of `Δ_III₁`
(`IsDeltaIIIOneValue`) for `c`, there are a value `v₁'` of `Δ_I` for the torus `T'` of `c'` with
these `a`-data and this `s_T`, and a value `v₃'` of `Δ_III₁` for `T'`, the image `γ_{T'}` of
`c'` and the same `s_T`, such that `v₁' v₃' = v₁ v₃`.

In LS the two factors are compared one at a time: `Δ_I` in Lemma 3.2.B and `Δ_III₁` in Lemma
3.4.A, when all data are transported by `Int(h' h⁻¹)`. The statement keeps only the product. The
invariant `inv(γ_H, γ_G)` of `T'` and the transport of the one of `T` differ by the class of
`σ ↦ x σ(x)⁻¹` with `x = h' h⁻¹`, and the splitting invariants differ by its inverse, so the
product is what is compared.

## `Weil.DeltaZeroAlongTransportReductionStatement`

The implication

`Weil.DeltaIDeltaIIIOneTransportStatement → Weil.DeltaIIITwoChoiceCocycleClassStatement →
  Weil.DeltaZeroAlongTransportStatement`,

at one universe `u`. `Weil.DeltaIIITwoChoiceCocycleClassStatement` says first that every function
`a` satisfying `IsDeltaIIITwoCocycle` for the data of admissible choices is a 1-cocycle of `W` in
`T̂` (LS §2.6), and second that any two such functions are cohomologous. The Δ_III₂ clause of
`Weil.DeltaZeroAlongTransportStatement` compares the pairings `pair T` and `pair T'` of the two
tori. The only link between them in `Weil.IsQuasiSplitTransferData` is the field `natural` of
`correspondence` (`Toral.IsTorusCorrespondence`, module
`Langlands.Endoscopy.TransferFactor.ToralRelativeStatements`), which applies only to 1-cocycles
(`IsDualCocycle`). That is where the first part is used.

## `Weil.DeltaZeroTransportConditionalStatement`

The implication

`Weil.DeltaIChoiceValueEqStatement → Weil.DeltaIIITwoChoiceValueEqStatement →
  Weil.DeltaIIITwoChoiceCocycleClassStatement → Weil.DeltaZeroTransportStatement`,

at one universe `u`. `Weil.DeltaIChoiceValueEqStatement` and
`Weil.DeltaIIITwoChoiceValueEqStatement` say that every value of `Δ_I`, respectively `Δ_III₂`,
for admissible choices is the value of the function `deltaI`, respectively `deltaIIITwo`, used in
`deltaZero`. The conclusion `Weil.DeltaZeroTransportStatement` is the transport step of the proof
of LS Theorem 3.7.A for quasi-split `G`.
