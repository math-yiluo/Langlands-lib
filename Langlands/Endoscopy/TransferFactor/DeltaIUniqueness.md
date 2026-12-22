# The value of `Δ_I` at admissible choices is unique

Module `Langlands.Endoscopy.TransferFactor.DeltaIUniqueness`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987):
§2.3 (the splitting invariant `λ(T)` and Lemma 2.3.A) and §3.2 (the definition of `Δ_I` as
`⟨λ(T_sc), s_T⟩`).

## Setting

The binders are those of `DeltaZeroIndependenceStatement` (module
`Langlands.Endoscopy.TransferFactor.RelativeStatements`) without the absolute value `v`: a
nonarchimedean local field `F` with separable closure `K`, the endoscopic datum `D`, the groups
`G` and `H`, and the fixed data `a₀`, `dsc`, `dG`, `dH`, `ℓ`, `pair`, `art`, `jH`, `s₀`, `sH`.
These satisfy `IsQuasiSplitTransferData`. `γ_G ∈ G(F)` is strongly regular
(`IsStronglyRegularPoint`), and `c : QuasiSplitChoice F K L G H` is admissible for
`(γ_H, γ_G)` (`IsQuasiSplitChoice`). The factor `deltaZero` (module
`Langlands.Endoscopy.TransferFactor.Relative`) uses the instance of the term for the data of `c`
shown below.

## Statement

`DeltaIChoiceValueEqStatement`: under these hypotheses, for every `v : ℂˣ`,

    IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT v →
    deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT = v

`IsDeltaIValue` (module `Langlands.Endoscopy.TransferFactor.SplittingInvariant`) says that `v`
is the Tate–Nakayama pairing of a splitting invariant `λ(T_sc)` with the restriction of `s_T`.
That invariant is computed for the splitting `dsc` and for some transport `aSc` of the `a`-data
to `T_sc`. `deltaI` picks one such value. So the statement says that `Δ_I` has exactly one value
for admissible choices.

## Provenance

The cocycle of `IsSplittingCocycle` involves choices: `h ∈ G_sc(K)` with
`Int(h) : T̄ ≅ T_sc`, the Weyl elements and Tits representatives `n(ω_T(σ))`, and the values of
`aSc` off the roots. LS Lemma 2.3.A says that the class `λ(T)` does not depend on `h`. With the
uniqueness of Tits representatives, and the fact that the splitting torus part uses `aSc` only
on roots of `T_sc` (the pull-backs of the roots of `T`), the class is unique. The Tate–Nakayama
pairing value is then unique (`existsUnique_hasTorusValue`). The statement records this
well-definedness for the Library's choice-based `deltaI`. Its hypotheses are those available
wherever `deltaZero` is evaluated at admissible choices.
