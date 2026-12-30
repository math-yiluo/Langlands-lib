# Evaluation of the open frame comparison on a test

This calculation applies the formula `HiggsFiber.open_frame_apply` in
`DiscTwistPoint` to a test $j:W\to U$ over the curve family. In the
disc product the test will be the mark and $U$ the complement of the
modifying discs. The argument only uses the specified factorization of
the test and the given frame data.

`openValue` evaluates a point in a pullback by the pullback adjunction,
using the identity on the underlying test to identify its composite
structure map. This evaluation commutes with maps and with maps from a
binary product. On sections, naturality of the adjunction in the test
identifies the result with restriction along `unitLeg`.

An open frame $f$ takes the reference pair $P$ to a pair $Q$ over $U$.
Apply it to a reference point $p$ over the test and evaluate by
`openValue`. The resulting bundle point `openFrameAt` has the same
lifted field as the reference point, by the field condition on $f$.
If the parameter lies in the chosen regular locus on $U$, and fields
above that locus lie in the specified open, `regular_at_test` gives the
corresponding inclusion for every bundle point over $W$.

For `openFrameAt_compare`, let $g$ take the open reference torsor with
section $s$ to $Z$ on the open, and let $i:Z\to R$ be a global comparison.
Assume an arrow $v$ from the twist of $Q$ by $R$ to $N$ carries the
translated frame, formed with $f$ and $i\circ g$, to the frame $k$ of
$N$ on the open. Write $z$ for the restriction of $g(s)$ to the test.
Then $v$ takes the twist representative $[i(z),f(p)]$ to $k(p)$, where
the pair frames are evaluated as above. Indeed, apply the open frame
formula to $p$, commute evaluation past the bundle map and twist quotient,
and use the formula for sections to recover $z$.
