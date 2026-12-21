# Image statements for transfer in local coordinates

These are conditional forms of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.2.4 pp. 34–35, I.4.9 pp. 91–94,
I.4.11(i) pp. 95–96 and I.4.12 pp. 96–101
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
For the application in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, §0.3 p. 14 (`agikms-2410-13504-v3-pdf`), see the discussion
of Arthur, Prop. 2.1.1 and Cor. 8.4.5(b), in [Reduction](Reduction.md).

Fix a [local family](LocalDiagram.md) over a nonarchimedean local field
of characteristic zero. Let $D$ be its diagram in the chosen Haar
coordinates, $m$ the normalized rows and $L$ the layers for a chosen
grading and individual proper Levi transfer existence. Given individual
existence on top, `LocalFamily.transfer` forms the product $T$ of the
individual transfers. `transfers` is the componentwise row identity.
`unique` applies single-datum uniqueness to each projection of another
transfer and then uses extensionality.

All four statements assume `RowLaws`, compatible data and individual
matching on top and on the proper pairs. They take the grading data as
an input. Their further hypotheses differ.

* `LocalInjectivityStatement` assumes the source grading property,
  detection on the invariant proper Levi cuspidal pieces and finite
  inversion on a set detecting cuspidal classes. It asks for injectivity
  of $T$.
* `LocalRangeStatement` assumes the source grading property, the target
  leading inclusion, lifting on the invariant proper Levi cuspidal pieces
  and the local comparison of [Elliptic](Elliptic.md). It asks for an
  extended map $U$ whose top coordinates give $T$ and whose proper
  coordinates are the transfers of constant terms. Its image must be
  exactly the extended families satisfying invariance, equality at every
  relevant Levi and zero restriction at every irrelevant Levi. The image
  of $T$ must be the projection of this subspace.
* `LocalCuspidalStatement` requires the same local comparison, with no
  leading inclusion, proper detection, lifting or inversion assumption.
  It asks for equality between the image of the intersection of source
  constant term kernels and the product of the fixed stable cuspidal
  spaces. Stable cuspidality uses both kinds of restriction.
* `LocalNonarchimedeanStatement` assumes the union of these inputs and
  asks for `NonarchimedeanStatement D m`. The theorem
  `LocalFamily.nonarchimedean_of_parts` proves the implication from the
  three preceding statements by using $T$, its row identity and its
  uniqueness, then taking the projected equality from the range assertion.

Here local comparison specifies compact support over a space of classes,
matching by cuspidal tests on compact open neighborhoods and cutoff of
cuspidal tests on such opens. The choice of this space and the partial
class map, these local analytic properties, the filtration and inversion
inputs, and individual transfer existence must be justified for the
endoscopic data in an application. No global range equality is included
among those inputs.
