# Conjugators for the change of Γ-splittings and Borel subgroups (statements, Weil-type data)

Module `Langlands.Endoscopy.TransferFactor.WeilSplittingChange`. It imports
`Langlands.Endoscopy.TransferFactor.WeilRelativeSteps` and states three things: the predicate
`IsSplittingChangeConjugator`, the statement `Weil.SplittingChangeConjugatorStatement`, and the
reduction `Weil.DeltaZeroSplittingChangeReductionStatement` of the splitting step
`Weil.DeltaZeroSplittingChangeStatement`.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §2.6 ((2.6.1), (2.6.2)), §3.5 and the proof of Theorem 3.7.A.

## Background

In LS §2.6 the embedding `ξ_T : ᴸT → ᴸG` attached to χ-data is built from a Γ-splitting
`(B, T, {X_α})` of `Ĝ` and an embedding `T̂ → Ĝ`. Its value at `w` is `r_p(w) n(ω_T(σ)) × w`. Here
`n(ω)` is the Tits representative of the Weyl element `ω_T(σ)` and `r_p` is the cochain (2.5)
for the gauge `p` given by the base. LS (2.6.1) and (2.6.2) state what happens when the splitting
or the Borel subgroup changes: `ξ_T` changes by conjugation by an element of `Ĝ`, so its
`Ĝ`-conjugacy class does not depend on these choices. In the matrix model of
`Langlands.Endoscopy.TransferFactor.ChiEmbedding`, such an embedding is described by its matrix
part `c : W → GL_n`, through `IsChiEmbedding`.

## `IsSplittingChangeConjugator`

Fix a matrix L-group `grp ≤ GL_n × W`, a root pairing `P` on `X`, `Y` with two bases `b`, `b'`,
two embeddings `j`, `j' : T̂ → GL_n`, simple root homomorphisms `x`, `x'`, one section `s` and
χ-data `χ`. Then `IsSplittingChangeConjugator grp P b b' ρX ρY q χ j j' x x' s h gc`, for
`h : GL_n` and `gc : W → T̂`, is the conjunction of four conditions:

1. `(h, 1) ∈ grp`, so `h` lies in the dual group.
2. `h j(t) h⁻¹ = j'(t)` for every `t ∈ T̂`.
3. Tits factor: for every `w` and every Tits representative `m` of `ω_T(w)` for the old data
   (`IsGaloisWeylTwist grp P b ρY q j x s w ω m`), there is a Tits representative `m'` for the new
   data with `h (m s(w)) h⁻¹ = j'(gc w) (m' s(w))`.
4. Gauge: for every choice `Λ, S, v₀, v₁` of the data of the χ-data cochain (`IsChiChoice`),
   there are such data `Λ', S', v₀', v₁'` and `t ∈ T̂` with
   `r_b(w) · gc(w) · t (w·t)⁻¹ = r_{b'}(w)` for all `w`. Here `r_b` and `r_{b'}` are the cochains
   `chiCochain` with the gauges `basePositive P b` and `basePositive P b'`, and `w·t` is
   `dualAct q ρY w t`.

The section `s` and the root pairing `P` are the same for both splittings.

In LS the conjugator is `h = g · n(μ)`. Here `g` is the element of `Ĝ` of (2.6.1) that carries
one Γ-splitting to the other, and `n(μ)` is the Tits representative of the Weyl element `μ` that
relates the Borel subgroups. If `μ = 1`, take `h = g` and `gc = 1`: conditions 3 and 4 then hold
with `m' = h m h⁻¹` and `t = 1`. This is the lemma `isSplittingChangeConjugator_of_conj` of
`Langlands.Endoscopy.TransferFactor.WeilSplittingChangeReduction`. If `μ ≠ 1`, conditions 3 and 4
carry the content of LS Lemma 2.1.A and (2.6.2).

## `Weil.SplittingChangeConjugatorStatement`

The data are the fixed data of `Weil.DeltaZeroSplittingChangeStatement`, with
`Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH`. Let `γ_G` be strongly
regular (`IsStronglyRegularPoint`) and let `c` be an admissible choice for `(γ_H, γ_G)`
(`IsQuasiSplitChoice`). Let the choice `{c with sT, base, baseH, dualTorus, rootHom, rootHomH}`
also be admissible. It keeps the root data `c.rootDatum`, `c.rootDatumH` of `c`, and its bases
are bases of those root data.

The statement asserts that there are two conjugators:

* `h`, `gc` with `IsSplittingChangeConjugator L.group c.rootDatum c.base base ρX ρY q c.weilChi
  c.dualTorus dualTorus c.rootHom rootHom s₀ h gc`, which compares the Γ-splittings of
  `ᴸG = L.group`;
* `h`, `gc` with `IsSplittingChangeConjugator D.group c.rootDatumH c.baseH baseH ρX ρY q c.weilChi
  c.dualTorus dualTorus c.rootHomH rootHomH sH h gc`, which compares the Γ-splittings of
  `𝓗 = D.group`.

Here `ρX` and `ρY` are the Galois representations on the character and cocharacter lattices of
`c.torus` (`characterLattice.galoisRepresentation`, `cocharacterLattice.galoisRepresentation`).

The new choice does not change the root data. This loses no generality for the splitting step: a
choice that also changes `rootDatum` and `rootDatumH` can be reindexed to the root data of `c`
without changing its admissibility or its `Δ_0` (`exists_reindexed_choice`,
`Langlands.Endoscopy.TransferFactor.ChoiceReindex`).

This module states `Weil.SplittingChangeConjugatorStatement` and does not prove it.

## `Weil.DeltaZeroSplittingChangeReductionStatement`

`Weil.DeltaZeroSplittingChangeReductionStatement` is the implication

`Weil.DeltaIIITwoChoiceValueEqStatement → Weil.DeltaIIITwoChoiceCocycleClassStatement →
Weil.SplittingChangeConjugatorStatement → Weil.DeltaZeroSplittingChangeStatement`,

with all four statements at the same universe. The first two statements and the conclusion are
those of `Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`. The theorem
`Weil.deltaZeroSplittingChangeReduction` of
`Langlands.Endoscopy.TransferFactor.WeilSplittingChangeReduction` proves it.
