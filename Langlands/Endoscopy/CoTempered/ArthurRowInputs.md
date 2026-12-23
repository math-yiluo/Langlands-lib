# Inputs for representations with Arthur's action on `GL_N(E)`

This module states two facts about representations of `GL_N(E)` and a reduction of
`ArthurRowStatement` (module `Langlands.Endoscopy.CoTempered.MixedRows`) to them. It does
not prove them. They split Arthur's construction of the representation `π_ψ` with its
normalized twisted extension (AGIKMS §1.4, from Atobe, Gan, Ichino, Kaletha, Mínguez, Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv 2410.13504; Arthur, *The endoscopic classification of representations*, §2.2) into
its part on L-parameters and its part on standard modules.

Throughout, `θ = glTwist σ N hσ` is the pinned twist of `GL_N(E)` attached to a continuous
automorphism `σ` of `E` over `F` with `σ * σ = 1`, and a representation `rep` is
*`θ`-stable* when some linear automorphism `S` of `rep` satisfies
`S (g · v) = θ g · S v` for all `g` and `v`, that is, when `rep ∘ θ ≅ rep`. The
representations are the smooth complex representations `MixedSign.Space.{u, max u l} F E N`,
as in `MixedOperators.ArthurRow`.

## `ConjugateSelfDualTwistStatement`

The hypotheses on `lift`, `Y`, `σ` and `c` are those of `ArthurRowStatement`: `lift` is an
optional quadratic Weil lift with `E = F` when `lift = none`; `Y` is a family of
A-parameters `Y j` of the Weil group of `E` of degrees `d j`, each conjugate-self-dual of
some parity for the conjugation data of `lift` (`HasParity` for
`ConjugationData.untwisted` when `lift = none`, for `q.aData` when `lift = some q`), with
`N = ∑ j, d j > 0`; `σ` is trivial exactly when `lift = none`; and `c` is a full local
Langlands correspondence for `GL` over `E` (`Correspondence.IsFullCorrespondence`). The
statement asserts: every representation `rep` of `GL_N(E)` whose L-parameter under the
Artin normalization of `c` is `⊕ associatedArtinRep (Y j)`
(`MixedOperators.HasParameter c Y rep pos`) is `θ`-stable.

Mathematically, the L-parameter `φ = ⊕ associatedArtinRep (Y j)` is conjugate-self-dual,
being a sum of conjugate-self-dual parameters: `φ^σ ≅ φ^∨`, where `φ^σ` is the conjugate of
`φ` by an element of the Weil group of `F` acting on `E` by `σ` (and `φ^σ = φ` when
`σ = 1`). The representation `rep ∘ θ` is isomorphic to the contragredient of the
`σ`-conjugate of `rep`, because the pinned twist is `σ` composed with the inverse transpose
up to an inner automorphism (Gelfand–Kazhdan). The local Langlands correspondence for `GL_N`
is compatible with Galois conjugation and with contragredients, so the L-parameter of
`rep ∘ θ` is `(φ^σ)^∨ ≅ φ`, and `rep ∘ θ ≅ rep` because the correspondence is injective.

## `TwistStableNormalizationStatement`

Let `σ` be a continuous automorphism of `E` over `F` with `σ * σ = 1`, let `ψW` be a
`σ`-invariant additive character of `E`, and let `rep` be an irreducible `θ`-stable
representation of `GL_N(E)`, `N > 0`. The statement asserts that `rep` has a linear
automorphism `action` with `action (g · v) = θ g · action v` that is Arthur's normalization
for `ψW` (`MixedOperators.ArthurNormalized σ hσ ψW rep action`).

This is the part of Arthur's construction on standard modules. By the Langlands
classification `rep` is the Langlands quotient of a standard module `I(π, s)`, with
irreducible tempered blocks and strictly decreasing real exponents. As `rep` is `θ`-stable,
uniqueness of Langlands data makes `I(π, s)` `θ`-stable. The pinned twist preserves the
upper unipotent subgroup and, as `ψW` is `σ`-invariant, the generic character of `ψW`
(`Endoscopy.entrywiseCharacter_upperTwist`); the Whittaker functionals of `I(π, s)` for
this character form a line, so an operator on `I(π, s)` intertwining `θ` can be scaled to
fix a nonzero Whittaker functional. That operator preserves the kernel of the Langlands
projection, which is the unique maximal proper subrepresentation, and so induces `action`
on `rep`.

## `ArthurRowReductionStatement`

`ArthurRowReductionStatement` is the implication
`ConjugateSelfDualTwistStatement → TwistStableNormalizationStatement → ArthurRowStatement`,
at the universe levels of `ArthurRowStatement`. In Arthur's construction the
representation `rep` is the one with L-parameter `⊕ associatedArtinRep (Y j)`, which exists
because `c` is full and is irreducible; `ConjugateSelfDualTwistStatement` makes it
`θ`-stable, `TwistStableNormalizationStatement` supplies `action`, and an irreducible
representation has finite length.
