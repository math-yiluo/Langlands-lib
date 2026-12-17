# The nonarchimedean reduction

`NonarchimedeanReductionStatement` is a conditional form of the argument
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (MW), I.4.11(i), pp. 95–96 and I.4.12, pp. 96–101
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The conclusion is exactly [the fixed-measure assertion](../SimultaneousTransfer.md)
`NonarchimedeanStatement D m` for the diagram and matching rows in question.

## Hypotheses and conclusions

1. Coverage of the extended pairs by top indices or proper occurrences is
   the combinatorial input to injectivity of projection. Individual
   existence of matching tests and determination on the regular locus
   (I.2.4, pp. 34–35) give the components of a unique linear transfer $T$
   on orbital quotients.
2. Every such $T$ must extend to the map of I.4.11 (4) by comparison with
   transfer of constant terms. The equations in `Layers.Comparison` include
   automorphism invariance, agreement at all occurrences of a relevant
   pair, and zero at irrelevant occurrences. They imply the forward
   inclusion in the projected simultaneous space.
3. The [filtration inputs](Filtration.md) are the source graded isomorphism,
   the leading inclusion on the target, and detection and lifting on the
   invariant cuspidal pieces of **proper** Levis. See I.4.2 p. 76 and
   I.4.12 (1)–(3) p. 97.
4. The [elliptic inputs](Elliptic.md) are finite inversion on a set
   detecting cuspidal classes, compact support in a space of classes,
   matching near each class and compact open cutoffs preserving cuspidality.
   The partial map $\pi$ assigns a class to a regular index when applicable.
   See I.4.9 pp. 91–94 and I.4.12 pp. 97–101, especially the local comparison
   on p. 100.

The conclusion includes injectivity of $T$, equality of its image with the
projection of the compatible families, and equality of the image of the
cuspidal subspace with the fixed stable cuspidal target. The intended
argument uses elliptic detection and gluing at the bottom of the filtration
and then the three filtered reductions. Neither image equality for the
ambient group is a hypothesis. Establishing these inputs on given local
data remains necessary.

## Relation to the classification

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, §0.3, p. 14
(`agikms-2410-13504-v3-pdf`, TeX companion §0.3), identify MW I.4.11 as
the result used for the compatible family assertion of Arthur, *The
Endoscopic Classification of Representations*, Prop. 2.1.1, p. 57, and
for the point invoked at the end of the proof of Cor. 8.4.5(b), pp. 495–496
(`arthur-2013-endoscopic-classification`). The statement here concerns
the local transfer on geometric orbital quotients. It does not formalize
Arthur's conclusions about packets or stable linear forms.
