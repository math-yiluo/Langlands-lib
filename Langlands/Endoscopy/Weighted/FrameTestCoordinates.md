# Evaluating a framed action in discrete coordinates

This is a categorical consequence of `DiscArrowFrames` for passing
from open frames to the frame test in a `LoopPresentation`.
Let $Y$ act on $T$ via $t$, with a framed action on restrictions to an
open. Write $D(R)$ for the set of frames of a translating object and
$F(M)$ for the fibre of a functor on acted-on objects. The construction
uses a difference object $\Delta(L,R)$ and a predicate on an isomorphism
$i:Z\simeq\Delta(L,R)$ together with frames of $Z,R,L$.

A `FrameTest` specifies how to move a target translation to the source
by a bijection of arrows, how to evaluate an open translating frame,
and how to identify $D(R)$ with $F(t(R,M))$ using an open frame of $M$.
Its hypothesis on arrows is conditional. If the shifted arrow carries
the source open frame translated using the image under $i$ of the open
frame of $Z$ to the target open frame, then preservation of the two
chosen frames under the original arrow is equivalent to the predicate.

`FrameTest.coordinates` constructs `FrameCoordinates` given discrete
coordinates for both kinds of local modifications and compatibility
with translation. Glue each translating label and evaluate its inverse
gluing frame. For each label of an acted-on object, use its glued
object and open frame to form the translated object and the chart.
The arrow bijection is `discreteRealization` followed by the inverse
of the shift. For each discrete arrow the open comparison needed by
the frame test holds by `discrete_shift_spec`, using the isomorphism
in that arrow. This proves the evaluation equivalence in the resulting
coordinates for every choice of the two frames.

`FrameCoordinates.presentation` takes a further hypothesis that the pairs
cover up to isomorphism. The discrete arrows then give precisely the
required arrow bijections, with change of translating factor measured by
an isomorphism of its gluing with the difference object.
