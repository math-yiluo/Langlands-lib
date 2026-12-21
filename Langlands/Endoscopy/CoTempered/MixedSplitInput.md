# The operator inputs of the mixed split from the GL Aubert sign

Source: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504. The module follows the proof of Lemma 7.6.2, which applies
Corollary 4.5.3 to `ψ̂'`, with `ψ̂'_+` the family without the GL occurrence and
`ψ̂'_- = φ_GL`. It also uses Lemma 4.4.4, which writes the quotient of pairings as
`β(ψ̂') / (β(ψ̂'_+) β(ψ̂'_-))`, and Proposition 4.5.2, which realizes each `β` as the
sign of the twisted GL Aubert dual.

## Provenance

The module is derived. It combines three results:

* the GL statement `MixedOperatorsGLStatement` of Proposition 4.5.2, from
  `Langlands.Endoscopy.CoTempered.MixedOperators`;
* the scalar identification `MixedFactorSign.beta_eq_of_terminal` of Lemma 4.4.4 (1);
* the structure `MixedSplit.Normalizations` of operator inputs that the mixed split
  consumes.

Each endoscopic factor packet of a family of transfers is the packet of an actual key:
by `PacketTable.endoscopic`, `(D.E y s).posPacket` is
`(D.choice y s).pos.eq ▸ B.packet (D.choice y s).pos.key`. So the positive factor
`T.pos s` of a packet comparison is a factor comparison between packets of keys, which
is the form Lemma 4.4.4 (1) needs.

## Declarations

All declarations are in the namespace
`Langlands.Endoscopy.CoTempered.MixedSplitInput`.

* `FactorInput σ hσ hc ψW c X D ea eb F₀` is the GL input for one factor comparison
  `F₀` from the packet of a key `a` to the packet of a key `b`, for a family `X` of
  A-parameters of `W_E`. Its fields are:
  * `src` and `tgt`: the representation `π_ψ` of `⊕ X j` and the representation
    `π_ψ̂` of `⊕ swapRep (X j)`, each with Arthur's action, as
    `MixedOperators.ArthurRow`;
  * `degree`: `∑ j, d j = b.G.degree`;
  * `srcRow` and `tgtRow`: rows identifying `src` and `tgt` with the GL rows `D.gl a`
    and `D.gl b`;
  * `β` and `terminal`: a terminal sign `β` of the actual Aubert complex
    `MixedOperators.sourceComplex` of `src` on `tgt`;
  * `signed`: the signed Aubert identity `MixedFactorSign.SignedIdentity` for `F₀`
    and the distribution of `MixedFactorSign.transport`, for every supporting shape;
  * `ecr1`: ECR1 at `b`;
  * `nonvanishing`: some principal matching pair at `b` with nonzero packet sum.
* `FactorInput.beta_eq`: `F₀.beta = I.β` (Lemma 4.4.4 (1), scalar part).
* `FactorInput.operators`: assume `MixedOperatorsGLStatement` and its hypotheses on
  the family. These are blockwise parity, temperedness away from `k`, the shape
  `φ₀ ⊠ S₂` of the block `k`, positive block dimensions, `σ = 1` exactly when there is
  no lift, a `σ`-invariant additive character `ψW`, and a full correspondence `c`. Then
  there are operators `MixedSign.Operators lift ψ μ X k F₀.beta` with twist `σ`. Their
  quotient is `GL_N(E)`-equivariantly isomorphic to `π_ψ̂`, and the isomorphism carries
  the action `A` of the comparison to Arthur's action.
* `normalizations`: let `Y` be a `MixedSplit.Family` and `T` a packet comparison from
  the hatted key `y` to the key `x`. Assume the following:
  * `MixedOperatorsGLStatement`;
  * the shape of the mixed block and positive block dimensions;
  * a `FactorInput` for the whole hatted family `Y.X` and the positive factor
    `T.pos 0`, between the keys `(D.choice y 0).pos.key` and
    `(D.choice x (T.move 0)).pos.key`;
  * a `FactorInput` for the family without the GL occurrence,
    `fun j : Fin Y.m => Y.X j.castSucc`, and the positive factor `T.pos s`;
  * `(T.neg 0).beta = 1`;
  * `(T.neg s).beta` equals the cross sign `MixedCross.sign` of the GL occurrence.

  Then `MixedSplit.Normalizations lift A₀ G ψ μ Y T s` is nonempty, at the universe
  `max u l` of the operators of `MixedOperatorsGLStatement`.
* `beta_quotient`: under the same `FactorInput`s and the same conditions on the
  negative factors,
  `T.beta 0 / T.beta s = whole.β / (plus.β * MixedCross.sign lift (fun _ => Y.X (Fin.last Y.m)))`.
  This is the quotient of scalars that the packet comparison uses to compare the
  pairings at `T.move s` and `s` on a singleton fiber (Lemma 4.4.4 (2)).

## Proofs

`FactorInput.beta_eq` applies `MixedFactorSign.beta_eq_of_terminal` to the fields of
the input. `FactorInput.operators` rewrites `F₀.beta` as `I.β` and applies
`MixedOperatorsGLStatement` to `I.src`, `I.tgt` and `I.terminal`.

`normalizations` applies `FactorInput.operators` twice. The first application is to
the whole family with mixed index `Y.k.castSucc`, using the parity and temperedness
fields of `Y`. The second is to the truncated family with mixed index `Y.k`, where
parity, temperedness and positivity restrict along `Fin.castSucc`; temperedness
restricts because `Fin.castSucc` is injective. The truncated family has the same mixed
block, so the shape hypothesis is the same. By definition
`T.beta 0 = (T.pos 0).beta * (T.neg 0).beta`, which equals `(T.pos 0).beta` because
`(T.neg 0).beta = 1`. This turns the operators at `(T.pos 0).beta` into the field
`whole`. The operators at `(T.pos s).beta` are the field `plus`. The hypothesis on
`(T.neg s).beta` is the field `minus`.

`beta_quotient` unfolds `MixedPairing.Comparison.beta` at `0` and at `s`, then
rewrites with the two conditions on the negative factors and with
`FactorInput.beta_eq` for both inputs.

## Scope

`MixedOperatorsGLStatement` is a hypothesis of `FactorInput.operators` and
`normalizations`. The fields of `FactorInput` and the conditions on the negative
factors are hypotheses. This file proves none of them.
