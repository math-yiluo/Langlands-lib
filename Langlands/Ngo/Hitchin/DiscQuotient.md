# The groupoid given by local diagonal arrows

This construction derives a groupoid presentation of the gluing and
twisting map from the calculation in `DiscAction`. The motivation is the
diagonal action of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.15, pp. 84–85.

## Realizing a presentation

For a functor $p:S\to T$, `ArrowPresentation` specifies types of arrows
between objects of $S$ and bijections with arrows between their images.
`Object` retains the objects of $S$ and uses those specified types as Hom
sets. Transport identities and composition along the bijections. This
makes `comparison` fully faithful and `project` a functor through which
$p$ factors up to the displayed natural isomorphism. When $T$ is a
groupoid the presentation is a groupoid. Essential surjectivity of $p$
makes `comparison` an equivalence.

## Application to Higgs pairs

Work over a perfect field with a smooth separated curve, a test algebra,
closed marked points with coordinates, a parameter and a reference pair.
The structure group and the commutative centralizer are affine, flat and
locally of finite presentation, and the invariant morphism is affine.
`PairFrames` asks for the bijections on the complement of the marks
compatible with the actual twisting bifunctor. `gerbeFrames` derives them
from a gerbe presentation on an open containing the preimage of the
regular semisimple locus, with the parameter there off the marks. It uses
regularity from the band and local relatedness from field conjugacy.

`localAction` first glues with frames, uses the framed twist and returns
to local modifications by `pairFramesEquivalence`. For objects $(M,B)$
and $(N,B')$ take a contracted product $D$ of $(B')^{-1}$ and $B$.
`LocalArrows` is the quotient of triples consisting of

* a tuple $L$ of local Picard modifications,
* an isomorphism of its gluing with $D.Q$,
* an arrow from the translate of $M$ by $L$ to $N$.

The relation changes $L$ compatibly with the last two data.
`localArrowsEquiv` combines `Representative.quotientEquiv` and the inverse
of `HiggsFiber.twistHomEquiv`. `diagonal` chooses a contracted product for
each pair of ends. `discEquivalence` uses essential surjectivity from
sections of torsors over the punctures to give the equivalence to the
Higgs fibre for this presentation.

The composition law here is defined by realization. The translation is
transported through framed gluing. Identification with an independently
constructed quotient by local affine Springer actions, passage to reduced
factors, properness, the Deligne–Mumford property and the homeomorphism
of Proposition 4.15.1 are outside this calculation.
