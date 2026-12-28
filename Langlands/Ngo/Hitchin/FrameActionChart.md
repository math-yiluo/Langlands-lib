# The action groupoid of the framed Picard atlas

Let $E$ represent the rigidified torsors over a field-valued parameter,
let $M$ be the group at the mark, and suppose the coefficient group is
smooth. This gives the action groupoid in the quotient description of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63).

For each scheme $T$ over the parameter field, `FrameAction` is the action
groupoid of $M(T)$ acting on $E(T)$ by [change of frame](FramingAction.md).
The functor `fromFrameAction` takes $a$ to the underlying torsor of the
universal family restricted along $a$. It is fully faithful by
`fromFrameActionFullyFaithful`. Concretely, `chartArrows` identifies
arrows between the objects at $a$ and $b$ with
$$
\{g\in M(T)\mid g\cdot a=b\}.
$$
Indeed the classifying point of `frameAt a` is $a$ by naturality and
the choice of the universal family. Apply `frameArrows` to both
restricted families and use these point identities. `chartMap` uses the
inverse bijection on the actual action groupoid. Its functor laws follow
from injectivity of the label, the identity formula and the composition
law in [the pullback calculation](FrameLabelPullback.md).
`chartLabel_pullHom` proves that the label of a pulled-back arrow is the
pullback of the label, with both endpoints identified by the
pseudofunctor comparisons.

The essential image on $T$ consists exactly of torsors with a frame over
$T$ (`mem_essImage_fromFrameAction`). One direction transports the
universal frame across an isomorphism. In the other direction the framed
object determines its classifying point and the desired isomorphism.
When the coefficient group is also affine, the same universal family
gives the [smooth surjective atlas](FramePresentation.md). Thus the
arrow description applies to the Čech groupoid of this atlas even on
tests where some torsors have no global frame.
