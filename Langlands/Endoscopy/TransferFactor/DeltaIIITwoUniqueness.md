# The value of `Δ_III₂` at admissible choices is unique

Module `Langlands.Endoscopy.TransferFactor.DeltaIIITwoUniqueness`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987):
§2.5 (the cochain `r_p` built from χ-data), §2.6 (the χ-data embeddings `ξ_T`, and the
statements (2.6.1), (2.6.2)), and §3.5 (the definition of `Δ_III₂` as `⟨a, γ⟩` and the references
to (2.6.1), (2.6.2) on p. 27).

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

`DeltaIIITwoChoiceValueEqStatement`: under these hypotheses, for every `v : ℂˣ`,

    IsDeltaIIITwoValue D c.rootDatum c.base c.rootDatumH c.baseH ρX ρY q (pair c.torus)
      (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH v →
    deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH ρX ρY q (pair c.torus)
      (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH = v

where `ρX` and `ρY` are the Galois representations on the character and cocharacter lattices
of `c.torus`. `IsDeltaIIITwoValue` (module `Langlands.Endoscopy.TransferFactor.DeltaIIITwo`)
says that `v = pair(a)(γ)` for a cocycle `a` with `ξ ∘ ξ_{T_H} = a · ξ_T`. Here `ξ_T` and
`ξ_{T_H}` satisfy `IsChiEmbedding` for the χ-data `c.weilChi`. `deltaIIITwo` picks one such value.
So the statement says that `Δ_III₂` has exactly one value for admissible choices.

## Provenance

In `IsChiEmbedding`, the matrix part of `ξ_T(w)` is `r_p(w) n(ω_T(σ)) s₀(w)`. It involves
choices: the representatives `Λ`, `S`, `v₀`, `v₁` of LS (2.5) and the Tits representatives
`n(ω)`. LS treat `ξ_T` as determined up to `T̂`-conjugacy by the χ-data, the Borel subgroup and
the Γ-splitting, and `Δ_III₂ = ⟨a, γ⟩` as one number. Different choices change `a` by a
coboundary, and the Langlands pairing kills coboundaries (`IsTorusPairing`). The statement
records this well-definedness for the Library's choice-based `deltaIIITwo`. LS do not state it
as a lemma. Its hypotheses are those available wherever `deltaZero` is evaluated at admissible
choices.
