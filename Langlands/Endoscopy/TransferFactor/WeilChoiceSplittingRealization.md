# Pinned dual groups for the Γ-splittings of admissible choices (statement, Weil-type data)

Module `Langlands.Endoscopy.TransferFactor.WeilChoiceSplittingRealization`. It imports
`Langlands.Endoscopy.TransferFactor.WeilRelativeStatements` and states one proposition,
`Weil.ChoiceSplittingRealizationStatement`. It proves nothing.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §2.6 (Γ-splittings of the dual group and the embedding `T̂ → Ĝ`), and §3 (the admissible
auxiliary choices). The facts on complex reductive groups used below are standard.

## Background

The fixed data `Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH` realize the
dual groups as pinned complex reductive groups. The field `dualG` gives a pinned complex dual
group `Ĝ : Cover.PinnedDualGroup dG.toSplitPinning.rootDatum dG.toSplitPinning.base
L.toMatrixLGroup` for which `s₀` is a pinned Weil section (`Cover.IsPinnedWeilSection`). The field
`dualH` gives the same for `Ĥ` inside `𝓗 = D.group` with the section `sH`. These pinnings are
indexed by the root data of the fixed `F`-splittings `dG` and `dH`.

An admissible choice `c` (`IsQuasiSplitChoice`) comes with its own maximal torus `T = c.torus`,
the root data `c.rootDatum` of `(G_K, T_K)` and `c.rootDatumH` of the roots of `T_H`
transported to `T`, bases `c.base`, `c.baseH`, an embedding `c.dualTorus : T̂ → GL_n` and simple
root homomorphisms `c.rootHom`, `c.rootHomH`. Through its field `deltaIIITwo`
(`IsDeltaIIITwoValue`), these data form Γ-splittings in the sense of LS §2.6 (`IsDualSplitting`):

* of `ᴸG = L.group`, with `(c.rootDatum, c.base, c.dualTorus, c.rootHom, s₀)`;
* of `𝓗 = D.group`, with `(c.rootDatumH, c.baseH, c.dualTorus, c.rootHomH, sH)`.

`IsDualSplitting` is a condition on matrices only. It does not say that these data are the
pinning of a pinned complex group. The comparison of two Γ-splittings in the Library,
`Cover.PinnedDualGroup.SplittingConjugacyStatement` and the lemmas on
`Cover.PinnedDualGroup.IsTransport` in `Langlands.Endoscopy.Cover.PinnedDualGroupChange`, is
phrased for pinned dual groups (`Cover.PinnedDualGroup`) with pinned Weil sections. The statement
of this module supplies that form for the Γ-splittings of admissible choices.

## `Weil.ChoiceSplittingRealizationStatement`

The data are those of `Weil.DeltaZeroSplittingChangeStatement`: a nonarchimedean local field `F`
with separable closure `K`, a topological group `W`, a twisted matrix L-group `L`, an endoscopic
datum `D`, a homomorphism `q : W → Gal(K/F)`, the fixed data `a₀, dsc, dG, dH, ℓ, pair, art, jH,
s₀, sH`, all in one universe `u`. Assume
`hD : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH`. Let `γ_H`, `γ_G` be
points and `c` an admissible choice for `(γ_H, γ_G)` (`IsQuasiSplitChoice`). Write `q_c` for `q`
with the continuity `hD.continuous`, as a continuous homomorphism. The statement asserts two
things.

1. There is `Dc : Cover.PinnedDualGroup c.rootDatum c.base L.toMatrixLGroup` such that
   * `s₀` is a pinned Weil section for `Dc` with respect to `q_c`
     (`Cover.IsPinnedWeilSection`);
   * `Dc.torusEmbedding t = c.dualTorus t` for every `t ∈ T̂`;
   * `Dc.rootEmbedding a = c.rootHom a` for every simple root `a` of `c.base`.
2. For every proof `hH` that the fibre of `D.group` over `1` is connected, there is
   `DcH : Cover.PinnedDualGroup c.rootDatumH c.baseH ⟨L.n, D.group, hH⟩` with the same three
   properties for `sH`, `c.dualTorus` and `c.rootHomH`.

So the Γ-splitting of each admissible choice is the pinning of a pinned complex dual group
realized in the same matrix L-group as the fixed one, and the fixed section is a pinned Weil
section for it.

## Why it holds

The argument is the same on the two sides; here is the `ᴸG` side.

* By `hD.dualG`, `Ĝ = L.dual` is the group of complex points of a connected reductive group
  `𝔊` over `ℂ`, embedded in `GL_n` as a closed subgroup.
* `c.dualTorus` is the torus embedding of `Ĝ` up to a change of coordinates that preserves the
  root data. The field `dualTorus_eq` of `IsQuasiSplitChoice` writes `c.dualTorus` as `jH`
  composed with the isomorphism of dual tori induced by `c.embedding` and an isomorphism
  `eH : T̄_H ≅ T_{H,K}` given by conjugation in `H(K)` (`IsConjugatingIso`). The field
  `admissible` (`IsAdmissibleEmbedding`) and `IsCompatibleDualTori` (`jH ∘ ℓ^∨ = jG`, from
  `hD.dualG`) turn this into `jG` composed with the isomorphism induced by an isomorphism
  `T̄_K ≅ T_K` given by conjugation in `G(K)`. The conjugating isomorphisms of `admissible` and
  of `dualTorus_eq` may differ by an element of the Weyl group of `H`, which acts on `T̂` through
  the Weyl group of `Ĝ`. Conjugation in `G(K)` carries the roots and coroots of `(G_K, T̄_K)` to
  those of `(G_K, T_K)`. So the image of `c.dualTorus` is the maximal torus `jG(T̂)` of `𝔊`, and
  `c.dualTorus` identifies the root datum of `(𝔊, jG(T̂))` with the dual of `c.rootDatum`. This
  agrees with `IsDualSplitting.roots_eq` and `IsDualSplitting.centralizer_le`.
* A root homomorphism `u : ℂ → Ĝ` for a root `β` of this torus (`IsDualRootHom`) is algebraic.
  The torus acts on `u(1)` through multiples of `β`, so `u` is a Laurent polynomial in its
  argument, and additivity makes it a polynomial. Hence `u` is the exponential of a root vector
  `X_β`. The simple root homomorphisms `c.rootHom a` therefore give a pinning of `𝔊` with
  respect to the Borel subgroup defined by `c.base`. The pinned group `Dc` is `𝔊` with this
  pinning, the same faithful representation as `Ĝ`, and the identification of root data above.
  Its torus embedding is `c.dualTorus` and its simple root embeddings are the `c.rootHom a`.
* For each `w`, conjugation by `s₀(w)` preserves `Ĝ`, because `(s₀(w), w) ∈ L.group`. On the
  closed subgroup `𝔊` of `GL_n` it is an algebraic automorphism. It maps `c.dualTorus(T̂)` to
  itself and permutes the simple root homomorphisms (`IsDualSplitting.section_torus`,
  `IsDualSplitting.section_root`), so it preserves the pinning of `Dc`. Through the χ-embedding
  of `IsDeltaIIITwoValue` (`IsChiEmbedding`, its Galois–Weyl twist), its action on `T̂` is the
  action of `q(w)` on `T̂` followed by an element of the Weyl group. This is the field `pinned` of
  `Cover.IsPinnedWeilSection`. The other fields (`mem`, `map_mul`, `locallyConstant`) come from
  `IsDualSplitting` and from `s₀` being a pinned Weil section for `Ĝ`.

The `𝓗` side uses `hD.dualH`, the Γ-splitting of `𝓗` given by `deltaIIITwo` and the section
`sH`. There `dualTorus_eq` already writes `c.dualTorus` as `jH` composed with the isomorphism
induced by `c.embedding` and a conjugation in `H(K)`, which carries the root datum of
`(H_K, T̄_{H,K})` to the roots of `T_H` transported to `T`, that is to `c.rootDatumH`.

The facts used here: conjugation in `G(K)` preserves root data, abstract root homomorphisms of a
maximal torus are algebraic, and conjugation by an element of `GL_n` that preserves a closed
subgroup is an algebraic automorphism of it. This module formalizes none of them.

This module states `Weil.ChoiceSplittingRealizationStatement` and does not prove it.
