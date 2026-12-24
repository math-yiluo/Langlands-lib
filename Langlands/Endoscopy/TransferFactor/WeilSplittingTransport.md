# Transports of pinnings between the Γ-splittings of admissible choices (statements)

Module `Langlands.Endoscopy.TransferFactor.WeilSplittingTransport`, namespace
`Langlands.Endoscopy.TransferFactor.Weil`. It contains two Prop-valued definitions and proves
neither:

* `Weil.SplittingChangeTransportStatement`;
* `Weil.SplittingChangeConjugatorOfTransportStatement`, which is
  `Weil.SplittingChangeTransportStatement → Weil.SplittingChangeConjugatorStatement`.

`Weil.SplittingChangeConjugatorStatement` is in
`Langlands.Endoscopy.TransferFactor.WeilSplittingChange`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271, §2.6, (2.6.1) and (2.6.2), pp. 19–20.

* (2.6.1): two Γ-splittings of `Ĝ` are conjugate under `Ĝ`, by an element fixed by the action of
  Γ.
* (2.6.2): a change of the Borel subgroup containing `T̂` is given by a Weyl element `μ` and its Tits
  representative `n(μ)`.

The statement here describes such a change of splitting in the matrix model of the Library, as a
transport of pinnings.

## `Weil.SplittingChangeTransportStatement`

The setting is that of `Weil.SplittingChangeConjugatorStatement`:

* fixed data with `Weil.IsQuasiSplitTransferData`;
* a strongly regular `γ_G`;
* admissible choices `c` for `(γ_H, γ_G)` (`IsQuasiSplitChoice`);
* new values `sT`, `base : c.rootDatum.Base`, `baseH : c.rootDatumH.Base`, `dualTorus`, `rootHom` and
  `rootHomH`, such that `{c with sT, base, baseH, dualTorus, rootHom, rootHomH}` is admissible.

Write `ρY` for the Galois representation on the cocharacters of `c.torus`. The statement asserts
two things.

On the side of `ᴸG = L.group`:

* the root pairing `c.rootDatum` is reduced;
* there are a homomorphism `δ : Gal(K/F) → Aut(c.rootDatum)`, an element `g ∈ GL_n(ℂ)` and a Weyl
  element `ω` of `c.rootDatum` with the following properties:
  * `DualTits.TwistData L.group c.rootDatum c.base ρY δ q c.dualTorus c.rootHom s₀` and
    `DualTits.TwistData L.group c.rootDatum base ρY δ q dualTorus rootHom s₀` both hold. So both
    Γ-splittings are pinned splittings with unique simple Tits elements satisfying the braid
    relations, `δ` lifts the Galois action on the cocharacters, and each `s₀(w)` acts on the dual
    torus by `q(w)` followed by a Weyl element. These are the same section `s₀` and the same `δ`
    on both sides.
  * `Cover.CanonicalEmbedding.IsPinningTransport L.group c.rootDatum c.base base c.dualTorus
    dualTorus c.rootHom rootHom g ω` holds: `(g, 1) ∈ L.group`, `ω` carries the simple roots of
    `base` onto those of `c.base`, `dualTorus = Int g ∘ c.dualTorus ∘ ω̂`, and
    `rootHom a = Int g ∘ c.rootHom (ω a)` for the simple indices `a` of `base`.
  * `s₀ w = g s₀(w) g⁻¹` for all `w`, that is, `g` is fixed by the action of `W` through `s₀`.

On the side of `𝓗 = D.group`, the same holds for `c.rootDatumH` and the section `sH`, with the
Γ-splittings `(c.dualTorus, c.baseH, c.rootHomH, sH)` and `(dualTorus, baseH, rootHomH, sH)`.

The element `g` corresponds to the Γ-fixed element of (2.6.1). The Weyl element `ω` corresponds
to the change of Borel subgroup in (2.6.2), with `μ` the name used in LS. For pinned dual groups
(`Cover.PinnedDualGroup`) with a common pinned Weil section, the existence of such a `g` that
commutes with the section is `Cover.PinnedDualGroup.SplittingConjugacyStatement` (module
`Langlands.Endoscopy.Cover.PinnedDualGroupChange`). This file neither assumes nor uses that
statement. `Weil.SplittingChangeTransportStatement` is stated for the Γ-splittings of admissible
choices directly.

## `Weil.SplittingChangeConjugatorOfTransportStatement`

This statement says that the transports of `Weil.SplittingChangeTransportStatement` give the
conjugators `IsSplittingChangeConjugator` of `Weil.SplittingChangeConjugatorStatement`. Its
mathematical content is LS (2.6.1), (2.6.2). The conjugator is `h = g n(ω) j(u)`, where `u` is the
product of `α(-1)` over the roots that `ω` makes negative. The Tits correction is the gauge-change
product at `δ(q w)`. The two statements are derived internal steps. They separate the matrix
computation that turns a transport of pinnings into a conjugator from the existence of the
transport.
