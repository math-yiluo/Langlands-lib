# Geometric inputs for ordered Aubert transfer

This is an internal reduction for the proof of (ECR2) in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
Theorem 5.4.1, pp. 102–103. For the identity component condition on the
unipotent radical see also §1.2, p. 17. The reduction uses the same
ordered cuts in all comparisons.

## The unipotent radical

`Cut.InnerLevel` asks for one compact level of the normalized Jacquet
calculation contained in the identity component. Suppose that the latter
has index two. The exhaustion clause of `DeepLevel.contracts` takes each
radical element into this level by conjugation by a power of a Levi element.
Normality of the component subgroup takes it back. This proves
`InnerLevel.radical` without a convergence hypothesis on the powers.

`OrderedCuts.OuterRadicals` concerns only even orthogonal groups and
representatives outside the plus subgroup. Such a representative requires a
good occurrence, whose positive block dimension forces positive degree.
The packet table then gives component index two. At each cut the criterion
allows an inner level or square roots of all the radical elements in the
ambient group, since every square belongs to a subgroup of index two.
At all other representatives the acting group already is the identity
component. This proves `OuterRadicals.connected` including degree zero.

## Transfer for the chosen lifts

`TestGeometry` requires the realization of group matching on the prescribed
support, the radical criterion above, measured descent, Levi matches,
`GridSpan` and lifts with both the orbital formula and compact averages.
`OrderedCriteria` lists six statements taken as hypotheses.

* [Support](OrderedSupport.md) gives preservation of support, and
  [measured descent](OrderedDescent.md) gives descent for the constant terms.
* [The image criterion](OrderedImage.md) gives pure tensor generation.
  [Ordered lifting](OrderedLifting.md) turns this into splitting of matches
  and turns pointwise Levi matches into smooth transfer.
* [Deep translation](OrderedDeep.md), using `Jacquet.DeepTranslateStatement`,
  supplies the character comparison on the very lifts carrying the orbital
  formula. The last implication of ordered lifting now gives `Lifts`.

This proves the five conclusions of `TestGeometry.transfer`. To get
`TestGeometry.inputs` one also supplies the three induction comparisons,
the presentations, an ordinary catalog when the extension is trivial,
the inner even group kinds, the relabeling of the rows, and
`OrderedPacketSignsStatement`. The discriminant identity follows from
[the determinant calculation](SwapDiscriminant.md), so the sign criterion
applies to the selected rows. The construction of the measures, matches,
compact levels and lifts on concrete groups is outside this reduction.
