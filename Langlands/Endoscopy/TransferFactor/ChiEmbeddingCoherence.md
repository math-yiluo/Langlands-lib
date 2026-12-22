# Coherence of the χ-data embeddings of Langlands–Shelstad §2.6

Module `Langlands.Endoscopy.TransferFactor.ChiEmbeddingCoherence`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§2.6: the embedding `ξ_T : ᴸT → ᴸG` attached to χ-data and a Γ-splitting,
`ξ_T(w) = r_p(w) n(ω_T(σ)) × w` on the Weil group, is a homomorphism, and with the χ-data and the
splitting fixed it is determined up to conjugation by `T̂` (the choices of representatives in
(2.5) and of Tits representatives only conjugate it). The same holds for `ξ_{T_H}` into `ᴸH`. §3.5
uses both facts when it defines the cocycle `a` by `ξ ∘ ξ_{T_H} = a · ξ_T`.

## Definition

`IsChiEmbeddingCoherent grp P b ρX ρY q χ j x s` is stated for a matrix model `grp` of an
L-group, a root pairing `P` with base `b`, Galois representations `ρX`, `ρY` on the character
and cocharacter lattices, `q : W → Γ`, χ-data `χ`, an embedding `j` of the dual torus, and a
Γ-splitting given by the root homomorphisms `x` and the section `s`. It is the conjunction of:

1. for every `c` with `IsChiEmbedding grp P b ρX ρY q χ j x s c` (module
   `Langlands.Endoscopy.TransferFactor.ChiEmbedding`) and all `w, w' ∈ W`,
   `c (w w') = c w · c w'`;
2. for all `c`, `c'` satisfying `IsChiEmbedding` for these data there is `h ∈ T̂` with
   `c' w = j h · c w · (j h)⁻¹` for all `w`.

`IsChiEmbedding` fixes the matrix part `c w` of `ξ_T(w)` separately for each `w`. The predicate
states LS's two claims about `ξ_T`. In the matrix model the group law of `grp` is
componentwise, so the first claim says that `w ↦ (c w, w)` is a homomorphism.

## Statement

`DeltaIIITwoChoiceCoherenceStatement` has the binders and hypotheses of
`DeltaIIITwoChoiceValueEqStatement` (module
`Langlands.Endoscopy.TransferFactor.DeltaIIITwoUniqueness`). These are a nonarchimedean local
field `F` with separable closure `K`; the endoscopic datum `D`; the groups `G` and `H`; and the
fixed data `a₀`, `dsc`, `dG`, `dH`, `ℓ`, `pair`, `art`, `jH`, `s₀`, `sH`, satisfying
`IsQuasiSplitTransferData`. In addition `γ_G ∈ G(F)` is strongly regular
(`IsStronglyRegularPoint`), and `c : QuasiSplitChoice F K L G H` is admissible for `(γ_H, γ_G)`
(`IsQuasiSplitChoice`). Write `ρX` and `ρY` for the Galois representations on the character and
cocharacter lattices of `c.torus`. The conclusion is the conjunction of

    IsChiEmbeddingCoherent L.group c.rootDatum c.base ρX ρY q c.weilChi c.dualTorus c.rootHom s₀

and

    IsChiEmbeddingCoherent D.group c.rootDatumH c.baseH ρX ρY q c.weilChi c.dualTorus
      c.rootHomH sH,

that is, LS §2.6 for `ξ_T` into `ᴸG` and for `ξ_{T_H}` into `ᴸH`, with the χ-data of `c`.

## Relation to `Δ_III₂`

`IsDeltaIIITwoCocycle` (module `Langlands.Endoscopy.TransferFactor.DeltaIIITwo`) relates a
function `a : W → T̂` to matrix parts `c_G` and `c_H` of χ-data embeddings on the two sides by
`c_H w = j (a w) · c_G w`. The matrix part `c_G w` acts on `j(T̂)` by conjugation as `w` acts on
`T̂`. Coherence then gives the two conclusions of `DeltaIIITwoChoiceCocycleClassStatement`
(module `Langlands.Endoscopy.TransferFactor.DeltaIIITwoCocycleClass`):

- multiplicativity of `c_G` and `c_H` makes `a` a cocycle;
- if `c_G' = j h_G · c_G · (j h_G)⁻¹` and `c_H' = j h_H · c_H · (j h_H)⁻¹`, then two such
  functions `a`, `a'` satisfy `a' w = a w · (w t) t⁻¹` with `t = h_H⁻¹ h_G`.

The coherence statement isolates the input from LS §2.6 that the cocycle-class statement needs.
It concerns the two embeddings separately and does not mention `a`.

This file states the coherence and does not prove it.
