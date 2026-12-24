# The degrees of the positive keys at `0` and at `s₁` in case (c)

The module `Langlands.Endoscopy.CoTempered.MixedAmbientDegrees` states one open statement,
`MixedAmbientFamily.HattedDegreesStatement`, and proves one corollary of it,
`MixedAmbientFamily.LocalInputs.hattedDegrees`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (cited as AGIKMS), §7.6
case (c). There the comparison of Lemma 4.4.4 for the ambient parameters is applied to the
hatted parameter at the label `0` and to the hatted parameter without its GL block at the
label `s₁`. The statement below is the dimension count behind this: the hatted parameter
and the positive key at `0` have the same degree, and removing the GL block corresponds to
passing to the positive key at the flip of the presentation. The paper uses this count
without stating it; its formulation here is internal to the Library.

## The statement

`HattedDegreesStatement` quantifies over a packet table with transfers `J`, a case `c`, a
chain `C`, a duality `dual` fixing `C.ρ` and the GL label `c.X.block`, names
`I : MixedKeys.Names c`, and a key pair
`P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)` for the replacement of
the case. `P.x` is the key, `P.p` its presentation, and `P.p.component P.p.flipAll` the
label of `P.x` obtained by flipping all GL blocks of the presentation.

Assume that the negative side `(B.P P.x).minus` at that label is a single block `b`. Let
`Y : MixedSplit.Family c.X.D.factors.lift A (swapRep c.X.D.factors.gl)` be a family of
A-parameters of the Weil group of `E` that is hatted in the sense of
`MixedMarkedSplit.Hatted c.X C c.blocks dual hρ hg`: it has a diagonal decomposition for
the replacement blocks, all members have positive degree, and its members are labelled by
the ambient blocks of the replacement, each member being conjugate to the tensor block of
an L-representation trivial on `SL₂` whose only Weil constituent is the catalog class of
its label. Then:

- the total degree `∑ j, Y.d j` is the degree of the positive key
  `(J.choice P.x 0).pos.key`;
- the total degree of `Y` without its last member, `∑ j : Fin Y.m, Y.d j.castSucc`, is the
  degree of the positive key `(J.choice P.x (P.p.component P.p.flipAll)).pos.key`.

The positive key at a label `s` has the positive side `(B.P P.x).plus s` as blocks (up to
twist), and the plus and minus sides at `s` together are the blocks of `P.x`. At `0` the
minus side is empty. At the flip it is the single block `b`, which is one of the GL blocks
of the presentation and has the degree of the last (GL) member of `Y`.

## The corollary

`LocalInputs.hattedDegrees` assumes `HattedDegreesStatement`. For local inputs
`L : MixedAmbientFamily.LocalInputs` of the key pair (with `y := P.y` and `p := P.p`) and a
hatted family `Y`, it gives the two equalities with the labels `L.move 0` and
`L.move L.s₁`, where `L.s₁ = L.move.symm (P.p.component P.p.flipAll)`. These are the degree
hypotheses of `MixedAmbientFamily.HattedAmbientStatement`. The hypothesis on the negative
side is the field `L.minus` of the local inputs. The proof rewrites `L.move 0 = 0` and
`L.move L.s₁ = P.p.component P.p.flipAll` and applies the statement.
