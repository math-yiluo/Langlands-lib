# From torus pairs to fibres of group covers

This is the group-fibre step of Kaletha, *Covers of reductive groups and
functoriality*, arXiv:2209.14357v2, §4.4, pp. 64–65. The two Cartesian
squares express the restriction to the common torus used before (4.4.1).
The comparison here uses the same torus coordinates in both squares.

Take a point $t$ of $S$ and two homomorphisms $d,e$ from $S$ to the base
groups. Let $i,j$ be their lifts from the degree $n$ torus covers $H,G$
to the group covers $C,J$. `IsPairLift` says that the torus pair over $t$
maps to the specified pair of group elements. `pairedFibre` evaluates a
function at a chosen such lift, with value zero when no lift exists.

Assume `IsPairedPrime` and that both cover squares are Cartesian.
`PairedFibreStatement` asserts that a unique lift exists precisely on the
product of the fibres over $d(t),e(t)$. Applied to `pairedPrime`, the
resulting function is zero off this product. It is anti-genuine on $C$ and
genuine on $J$ for every normalization scalar. Evaluating it on the images
of a torus pair gives the original torus formula.

The images under another pair of Cartesian restrictions have the same
value if the torus formula is unchanged. If the pinning function $P$ is
replaced by a genuine function $P'$, the multiplier is $P(r)P'(r)^{-1}$
at a root lift $r$ over $t$ with $P(r)\ne 0$. This comparison treats one
pair of fibres at a time. It does not assert that arbitrary stable conjugates
have already been put in common coordinates or identify the multiplier
with a Tate–Nakayama pairing.
