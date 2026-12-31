# The torsor frame test for an open Higgs pair

For a commutative group scheme and a test $W$, the frames of a torsor
$R$ are its sections over $W$. The difference `torsorDifference` of
$L$ and $R$ is $L^{-1}\otimes R$. Given $i:Z\simeq L^{-1}\otimes R$
and sections $z,r,l$ of $Z,R,L$, `torsorFrameTest` is the equation
\[
 i^\flat([l,z])=r
\]
for the transposed map $i^\flat:L\otimes Z\to R$.
`TorsorCoordinates` specializes `FrameCoordinates` to this test.

The construction `higgsFrameTest` uses an open over the family of
curves, a reference Higgs pair $P$, and a point $p$ of its restricted
bundle over the test mapping to that open. It assumes regularity and
local relatedness as in `restrictedFrames`, a section of the restricted
reference torsor, and a regular locus for the stabilizer evaluation
containing the fields over the open by the indicated parameter condition.
The functor of frames is `fieldFrames` for the field of $p$ viewed over
the original test.

For an open frame $f$ of a pair $M$, take the bundle point $p_f$
obtained by applying $f$ to $p$. It has the specified field by
`openFrameAt_field` and is regular by `regular_at_test`. Thus
`twistFrameChart` identifies the frames of $R$ with those of the
twisted pair by $r\mapsto [r,p_f]$. Evaluate an open torsor frame by
applying it to the reference section and restricting to the test.
Move the target twist across a map of twisted pairs by `twistHomEquiv`.
If the resulting arrow has the prescribed open frame comparison,
`openFrameAt_compare` shows it takes $[i(z),p_f]$ to the target point.
Now `change_frame_iff` identifies preservation of the two product frames
with the displayed equation. Equality in the fixed-field subtype is
equality of the bundle points, which completes the test.

For coordinates on a test of a rigidified family that cover all objects
up to isomorphism, `torsorChartsOfCoordinates` uses their sections and
charts verbatim. The comparison is the identity on the specified
isomorphisms, and the equation above is precisely evaluation on the
frame of the product of the target and loop torsors.
