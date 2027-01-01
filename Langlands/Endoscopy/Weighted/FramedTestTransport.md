# Transport of frames and evaluation on a parameter test

Let $G$ be a group scheme on a scheme $S$, $V$ a scheme over $S$ and
$U$ a scheme over $V$. Take automorphisms $e$ of $V$ over $S$ and $d$ of
$U$ as a scheme such that the structure map $U\to V$ intertwines them.
For commutative affine $G_V$, `FramedTorsor.restrictClassesEquiv` is the
multiplicative automorphism of classes of $G_V$-torsors with a frame over
$U$ given by pullback. Its inverse uses the inverse square. On torsors,
`restrictComp` and `restrictId` give the comparison maps proving both inverse
laws on classes. Multiplicativity is `restrictClasses_mul` of
`RigidifiedGroupFunctor`.

`evaluateFrame` precomposes a frame with $j:Z\to U$ over $V$. When a map
$i:Z\to Z$ lies over $e$ and $j i=d j$, `restrict_evaluateFrame` shows
that this operation commutes with pullback. The torsors agree by
construction, and the equality of the two frames can be checked after
projection to the original torsor by `FramedTorsor.frame_ext`.

For a family of curves $X$ over a base, let $a$ be a parameter over $A$
with mark $x:A\to X$ and rigidified Picard representation $Y$ for $J$.
Take a test $f:T\to A$ and an automorphism $r$ of $T$ over the base satisfying
$f r=f$. The induced automorphisms are `testShift` on the test over $A$
and `testCurveShift` on the family over the coefficient scheme. The mark
intertwines the two by `testMark_natural`. By `parameterTestRec`, the
representation law `RigidifiedRepresentation.point_natural` applies to the
pulled back parameter and proves `framedPoint_shift`.

Suppose $U$ maps monomorphically to the curve family over $T$, is preserved
by the induced automorphism with specified lift $d$, and contains the mark
via $j$. Then the square for $j$ commutes by cancellation of the monomorphism.
Combining the two evaluation results gives `framedPoint_shift_open`.
Evaluating the transported frame gives the original representing point
precomposed with the test automorphism.
