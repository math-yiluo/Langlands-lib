# Generating the adelic frame group and proving unimodularity

`frameStabilizerJoin` is the join of the stabilizers at levels zero and $a$.
For an invertible symmetric coefficient over a rational division algebra with
involution of the second kind and a normalized frame family,
`IsNormalizedFrameFamily.frameStabilizerJoin_eq_top` shows that these
stabilizers generate the adelic group. `frame_rightInvariant` deduces right
invariance of every Haar measure if the two stabilizers have finite rational
covolume.

## Generation

On the zero fiber the representative is $(0,1,0)$ and the representative at
$a$ is $(1,0,0)$. Thus the two inclusions of the real and finite groups send
the generated subgroups of `HermitianFrameGeneration` into the join. Almost
every real point has invertible middle entry. At almost every finite point
the two determinants are coprime and a shear in the generated subgroup gives
an invertible middle entry. The chart lemma now puts almost every adelic
point on this fiber in the orbit of the join.

For any group element $g$ choose a point in that orbit whose translate by
$g$ belongs to the same orbit. This is possible since the fiber measure is
nonzero and invariant. If $x$ and $y$ in the join represent the two points,
then $xg=ky$ for some $k$ in the zero stabilizer. Hence $g$ belongs to the join.

## Modular character

A stabilizer of finite rational covolume has bi-invariant Haar measure.
The normalized fiber is invariant, nonzero and concentrated on the orbit.
The orbit criterion `modularCharacter_stabilizer` then puts the stabilizer
in the kernel of the ambient modular character. Applying this argument at
the two distinguished levels and using generation makes that character
trivial on the whole group.
