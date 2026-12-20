# Outside Hecke words in a covering convolution

`KPLabelConvolutionWordStatement` states a compatibility needed to express
outside Hecke moments by single convolutions on the rank-two cover of twist
zero. The initial kernel $k$ is continuous, compactly supported and
anti-genuine. On products of a pure archimedean element $g$ and a finite
element $y$ its value is $b(g)$ times the finite tensor at $y$, with
anti-genuine tests on a finite set $V$ and unit tests at the remaining
tame places.

Take a word in three corner tests per outside place, allowing the Hecke
involution on each letter. `kpTraceInsertWord` inserts these tests by
left convolution along the specified local embeddings, using the same
local Haar measures as the word operator. The resulting kernel is again
continuous, compactly supported and anti-genuine. It has the same factor
$b$, and its finite factors are given by `kpJointWordCover`, including
when a place occurs more than once. Its full Haar integral against the
right action on the automorphic quotient equals the word operator applied
to the integral of $k$ on every vector. The quotient measure is finite
and right invariant.

This internal statement specializes local insertion and the restricted
tensor construction to a finite tensor times an arbitrary pure
archimedean factor. It requires no pure tensor decomposition of $b$.
