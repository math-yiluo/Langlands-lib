# The cocycle `a` of `Δ_III₂` at admissible choices: cocycle property and class

Module `Langlands.Endoscopy.TransferFactor.DeltaIIITwoCocycleClass`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987):
§2.5 (the cochain `r_p` built from χ-data and Lemma 2.5.A, Corollary 2.5.B), §2.6 (the χ-data
embeddings `ξ_T`, the claim that they are homomorphisms, and the statements (2.6.1), (2.6.2)),
and §3.5 (the definition of `a` by `ξ ∘ ξ_{T_H} = a · ξ_T` and of `Δ_III₂` as `⟨a, γ⟩`, p. 27).

## Setting

The binders and hypotheses are those of `DeltaIIITwoChoiceValueEqStatement` (module
`Langlands.Endoscopy.TransferFactor.DeltaIIITwoUniqueness`): a nonarchimedean local field `F` with
separable closure `K`, the endoscopic datum `D`, the groups `G` and `H`, and the fixed data `a₀`,
`dsc`, `dG`, `dH`, `ℓ`, `pair`, `art`, `jH`, `s₀`, `sH`, satisfying `IsQuasiSplitTransferData`;
`γ_G ∈ G(F)` is strongly regular (`IsStronglyRegularPoint`), and
`c : QuasiSplitChoice F K L G H` is admissible for `(γ_H, γ_G)` (`IsQuasiSplitChoice`). Write
`ρX`, `ρY` for the Galois representations on the character and cocharacter lattices of `c.torus`,
and `Cocycle(a)` for

    IsDeltaIIITwoCocycle D c.rootDatum c.base c.rootDatumH c.baseH ρX ρY q c.weilChi
      c.dualTorus c.rootHom c.rootHomH s₀ sH a

(module `Langlands.Endoscopy.TransferFactor.DeltaIIITwo`): `a : W → T̂` with
`ξ ∘ ξ_{T_H} = a · ξ_T`, where `ξ_T` and `ξ_{T_H}` satisfy `IsChiEmbedding` for the χ-data
`c.weilChi` and the Γ-splittings of `c`.

## Statement

`DeltaIIITwoChoiceCocycleClassStatement`: under these hypotheses, the conjunction of

1. every `a` with `Cocycle(a)` satisfies `IsDualCocycle q ρY a`, that is,
   `a(w w') = a(w) · (w a(w'))` for all `w, w' ∈ W`; and
2. for all `a₁`, `a₂` with `Cocycle(a₁)` and `Cocycle(a₂)` there is `t ∈ T̂` with

       a₂(w) = a₁(w) · (dualAct q ρY w t · t⁻¹)   for all w ∈ W,

   that is, `a₁` and `a₂` differ by a coboundary.

## Provenance

`IsChiEmbedding` (module `Langlands.Endoscopy.TransferFactor.ChiEmbedding`) asks, for each `w`
separately, that the matrix part of `ξ_T(w)` be `r_p(w) n(ω_T(σ)) s₀(w)`, with the
representatives `Λ`, `S`, `v₀`, `v₁` of LS (2.5) and a dual Tits representative `n(ω)`; it does
not ask `ξ_T` to be a homomorphism, and `IsDeltaIIITwoCocycle` does not ask `a` to be a cocycle.
LS prove in §2.6 that `ξ_T` is a homomorphism (by Lemma 2.1.A on Tits representatives and
(2.4)–(2.5) on `r_p`); since `ξ ∘ ξ_{T_H}` and `ξ_T` then are homomorphisms agreeing with the
same action on `T̂`, their quotient `a` is a cocycle. This is part 1. Changing the
choices `Λ`, `S`, `v₀`, `v₁` and the Tits representatives changes `ξ_T` and `ξ_{T_H}` by
`T̂`-conjugation and so changes `a` by a coboundary (LS §2.5–§2.6); this is part 2.

Together with `IsTorusPairing` (multiplicative on cocycles, trivial on coboundaries) the two parts
show
that `pair(a)(γ)` does not depend on the cocycle chosen, which is the content of
`DeltaIIITwoChoiceValueEqStatement`; in addition, they let a change of χ-data, which multiplies
`a` by a cocycle built from the quotient χ-data (LS (2.6.3)), be evaluated through
`IsTorusPairing.map_mul`.
