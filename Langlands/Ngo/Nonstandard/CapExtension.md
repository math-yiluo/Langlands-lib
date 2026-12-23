# Extending equivariant endomorphisms and specializing caps

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, the last step of
the proof of Proposition 7.7.4 uses intermediate extension and the fibre
functor. This module gives the endomorphism form of that argument for the
[contraction criterion](CapTransport.md).

Let $J:C\to D$ be an additive restriction between preadditive categories,
with [intermediate extension](../../Geometry/Perverse/IntermediateExtension.md)
$I$. Suppose $X$ has no boundary for $J$. Then
`intermediate_mapEnd_bijective` shows that restriction gives a bijection
from the endomorphisms of $X$ onto those of $JX$. Indeed $X$ is isomorphic
to $I(JX)$. Both $I$ and $J\circ I$ induce bijections on endomorphisms,
the first by full faithfulness and the second by its isomorphism with
the identity. Cancellation and conjugation by the chosen isomorphism
give the result for $X$.

`additiveMapEnd` takes the ring map induced by an additive functor.
`endEvaluation` also chooses linear coordinates on a functor value in a
module category. Its evaluation formula conjugates the underlying linear
map by these coordinates. `liftIntertwiners` constructs a ring map in the
other direction when each equivariant endomorphism has a unique lift
through a given ring map. Uniqueness proves preservation of zero, one,
addition and multiplication.

`HasCapTransport.of_intermediate` takes additive functors on $D$ and $C$
for the generic and specialized evaluations. It assumes each intertwiner
on the generic space is realized uniquely by an endomorphism of $JX$.
Restriction then gives a unique lift to $X$. Composing the resulting
ring map with specialized evaluation transports all intertwiners. Each
generic cap in the chosen image must commute with the local action, and
one endomorphism of $X$ must realize both that generic cap and the
corresponding specialized cap. Uniqueness identifies this endomorphism
with the constructed lift and proves the cap identity. These evaluation
and compatibility hypotheses are the remaining geometric inputs.
