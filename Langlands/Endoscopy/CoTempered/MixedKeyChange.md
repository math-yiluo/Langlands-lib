# Key changes from the actual Aubert complex of a GL row

The module `Langlands.Endoscopy.CoTempered.MixedKeyChange` constructs the key changes
`MixedComparisonKeys.KeyChange` of the module `MixedComparisonPair` from the actual
Aubert complex of a representation of `GL_N(E)` with an operator. These key changes
are the data `Kc s` that `MixedInducingComparisonStatement` and
`MixedAmbientComparisonStatement` take at every `s`. The constructions and their
lemmas have complete proofs from results in the Library. The module also states
`KeyChangeScalarStatement`, the scalar part of AGIKMS Lemma 4.4.4 (1) for a key
change, and does not prove it.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv 2410.13504 (cited as AGIKMS). The
module `MixedFactorSign` formalizes the scalar part of AGIKMS Lemma 4.4.4 (1): the
scalar of a factor comparison is the terminal sign of the actual Aubert complex of a
representation of `GL_N(E)` with an operator, read through the GL transport
`MixedFactorSign.transport`. In the proof of AGIKMS Proposition 4.5.2 the source is
`π_ψ` and the target `π_ψ̂`, both with Arthur's action; the module
`MixedSplitOrdinary` names this terminal sign `ordinaryBeta`. The comparison
statements of `MixedComparisonPair`, written for §7.6 case (c), take the change of the
positive key at every `s` as a `KeyChange`; this module builds such key changes from
that GL transport.

## Contents

Throughout, `σ` is an automorphism of `E` over `F` with `σ * σ = 1`, and a row
`MixedOperators.Row σ hσ U op (D.gl x)` identifies a representation `U` of `GL_N(E)`
with an operator `op` with the GL data of the key `x`: a topological group
isomorphism `group` from `GL_N(E)` carrying the pinned twist to the twist of `x`, and
a module isomorphism carrying the action and `op` to the representation and the
extension of `x`.

- `rowChange src tgt` is the change of GL coordinates `src.group ∘ tgt.group⁻¹`,
  from the GL group of the key of `tgt` through `GL_N(E)` to the GL group of the key
  of `src`. `rowChange_symm_twist` shows that its inverse carries the twist of the
  source key to the twist of the target key.
- `transport_changeGL`: the coordinate change `changeGL` of the GL transport
  `MixedFactorSign.transport hc hN rep finite action twists shape supported src tgt`
  is `rowChange src tgt`, for every supporting shape.
- `change_of_eq`: a row change `PrincipalCuts.Row.Change` along a coordinate change
  `e` is one along every coordinate change equal to `e`.
- `KeyChange.ofTerminal`: let `(rep, action)` be a representation of `GL_N(E)` of
  finite length with an operator twisting by the pinned twist of `σ`, `src` its row
  at the key `a`, `tgt` a row of `(U, op)` at the key `b`, `N = b.G.degree`, and let
  the actual Aubert complex `MixedOperators.sourceComplex` of `(rep, action)` have the
  terminal sign `β` on `(U, op)` (`MixedOperators.TerminalSign`). Given the equality
  of the groups of `a` and `b`, principal orbital rows at `a` and at `b` presenting
  the principal matching relations, for every row at `b` a row at `a` and a row change
  between them along `(rowChange src tgt)⁻¹`, and the equality of the Haar measure of
  `a` with the image of the Haar measure of `b` under `rowChange src tgt`, it is the
  key change
  whose transport is `MixedFactorSign.transport` with a supporting shape of the
  terminal sign. Its terminal identity, cut distribution `= β ·` twisted character
  at `b`, is `MixedFactorSign.cuts_eq_of_terminal`.
- `KeyChange.ofTerminal_changeGL`: the coordinate change of `KeyChange.ofTerminal` is
  `rowChange src tgt`.
- `KeyChange.twisted_eq`: for every key change `X` from `a` to `b` with sign `β`,
  the twisted distribution `X.twisted` at `f` is `β` times the twisted character at
  `b` of the test `f ∘ X.Y.changeGL`.
- `KeyChange.ofOrdinary`: the key change of `KeyChange.ofTerminal` for the Arthur row
  `src` of a family `X` of A-parameters of the Weil group of `E` and the Arthur row
  `tgt` of the swapped family, with a block `X k` of the shape `φ₀ ⊠ S₂` and the other
  blocks tempered, read at `a` and `b` by the rows `srcRow` and `tgtRow`. Its sign is
  `MixedSplitInput.FactorInput.ordinaryBeta`, the terminal sign supplied by
  `MixedOrdinarySwapStatement` (`ordinaryBeta_terminal`), the sign that
  `MixedSplitInput.FactorInput.ofOrdinaryBeta` prescribes for a factor input.
- `KeyChange.ofFactorInput`: the key change of `KeyChange.ofTerminal` for the rows and
  the terminal sign `I.β` of a factor input `I` (`MixedSplitInput.FactorInput`).

## `KeyChangeScalarStatement`

Let `X` be a key change from `a` to `b` with sign `β`, and let `F₀` be a factor
comparison `MixedPairing.Factor` from the packet of `a` to the packet of `b` (both
read along equalities `B.P a = P`, `B.P b = P'`). Assume ECR1 at `b` and that some
principal matching pair at `b` has nonzero packet sum
(`MixedFactorSign.Nonvanishing`). Then `F₀` satisfies the signed Aubert identity
`MixedFactorSign.SignedIdentity` on the cut distribution `X.Y.cuts` if and only if
`F₀.beta = β`.

This is the argument of `MixedFactorSign.beta_eq` and
`MixedFactorSign.signed_of_beta_eq`, with the terminal identity of the key change in
place of the detection of the sign by the transport: on a matching pair `(f, t)` at
`b` the cut distribution is `β · Θ_b(f)`, the transform of the packet of `a` is
`F₀.beta` times the packet sum at `b`, and ECR1 identifies the packet sum with
`Θ_b(f)`. The nonvanishing hypothesis is used only for the forward direction.

## Inputs that remain

The constructions take the geometric data of `TransportMatchingStatement` as
hypotheses: the principal orbital rows at both keys with their presentations, the row
change and the Haar compatibility, all stated for `rowChange src tgt`, so that they do
not mention the transport. The module does not prove `β ^ 2 = 1` for the terminal
sign, which the comparison statements of `MixedComparisonPair` assume.
