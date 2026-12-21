# The scalar relation on the given co-tempered packet

`Langlands.Endoscopy.CoTempered.scalarReduction` proves
[`ScalarReductionStatement`](ScalarReduction.md). Write $x=G.\mathrm{key}(\psi)$,
$B=L.\mathrm{table}(G.\mathrm{extension})$ and $R=L.\mathrm{ops}(G.\mathrm{extension})$.
For every presentation $p$ of $x$ the proof gives an occurrence matching $N$
satisfying `R.Realizes p N` and `R.Acts p N`. In particular, for a word $z$,
a marked occurrence $j=(d,b)$, the class $c$ of $d$ and **every** intertwiner
$\iota$ from the model of $b$ into the induction of $c$, the equation is

$$
 R.\mathrm{selfMap}(p,z,c)(\iota v)
 = B.\mathrm{sign}\bigl(x,N.\mathrm{matchOcc}(j),p.\mathrm{component}(z)\bigr)\,\iota v.
$$

The operator includes the inducing pairing. The component on the right has
no shift by the Arthur element. The conclusion concerns scalar action.
The distributional relation enters the proof at the original tempered parameter.

## The packet and the tempered calculation

`scalarReductionOf` combines five reductions. At the top and at each maximal
stage, `TemperedInput` makes the map from occurrences of the original tempered
packet to its support bijective. In particular equal labels give equal
occurrences. In `dualFree`, pull two occurrences back through the equivalence
in the Aubert assignment. Equality of their new labels gives equality of the
old labels by injectivity of the duality and of transport along the equality
of the underlying groups. This proves multiplicity one for the assigned packet.

At a maximal stage the group is either $G$ itself or has strictly smaller
standard degree. In the first case `atTempered` uses the tempered clause of
`PacketInput` for the original parameter of the swap. In the second it uses
the clause for all parameters in smaller degree. This supplies the character
identities and the distributional intertwining relation on the same table.

Take two distinct summands of one induction and the tempered splitting in
`PairedInductions`. In `counted`, equality of two tempered constituent labels
forces equality of the matched ambient occurrences by multiplicity one.
Injectivity of the matching now identifies the marked occurrences. Their
first coordinates give disjointness for distinct inducing classes, and over
a fixed inducing occurrence the second coordinates give multiplicity one.
The finite group action gives finite order by `finiteActionOrder`.
With these facts, character independence, the sign pairing, ECR2 and the
distributional relation, [`actsOfALIR`](../Classification/ActsOfALIRProof.md)
gives the scalar action for this very tempered matching. Thus `compare`
can use the two specified ranges, their distinct indices and the matched
Aubert model unchanged to obtain `AubertPair`.

## From the marked summand to every word

At the maximal stage, `aubertPairs` turns these comparisons into
`ComparesPairs`, allowing either ordinary or componentwise comparison.
`aubertRestriction` transfers injectivity of the tempered pairing to the
assigned packet. Each component representative satisfies $s+s=0$, so each
character value squares to one. With the presentation supplied by the local
system this proves `Paired`.

The specialized diagrams and equation (⋆) in `HasStarTests` give the
reflection action on one summand per inducing occurrence by `starSummand`.
`localHalving` combines this action with the pair comparison and the
restriction of characters in `Realizes`. This proves `OnSummand` for the
full flip at every occurrence of the one-block presentation.

At the top, `aubertRestriction` applied to `PacketInput` and `DualInduction`
gives `R.Compatible x`. Hence each presentation has a realized matching.
`localTower` uses multiplicity one, the normalized towers for the realized
splittings and the maximal reflection calculation just proved to conclude
`R.Scalar x`. The theorem `scalarReduction` supplies all five proofs to
`scalarReductionOf`. The assignment, tempered inputs including pairing
bijectivity, dual induction, towers, diagrams and operator comparison data
remain hypotheses of the reduction.

## Source

This is a conditional form of the argument for Theorem 1.10.5(2) of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
See Lemma 1.10.2 and Hypothesis 1.10.4, pp. 31–32, for the tempered
calculation and the two ranges of packet input, Lemmas 6.2.1 and 6.3.2,
pp. 104–108, for the two reductions, and Corollary 6.5.2, pp. 118–119,
for the marked summand equation. The proof here assumes the specialized
diagrams and (⋆) at the indicated stages.
