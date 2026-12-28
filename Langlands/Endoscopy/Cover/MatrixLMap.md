# The L-embedding from a matrix label

`MatrixLMapStatement` gives the topological L-embedding of Kaletha,
*Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
(3.1.4), p. 47, for normalized lifts of a fixed representative of the
adjoint cochain. It uses the transition of (2.6.2), p. 33.

The ambient group is `L`, a subgroup of $\mathrm{GL}_n(\mathbb C)\times
\Gamma$. The full subgroup `B.group` has kernel `B.dual`. In particular,
for `B = D.matrixLGroup` from `PinnedDualGroupLSplitting` and `L` the
ambient group of the endoscopic datum $D$, these are `D.group` and
`D.dual`. The parameter source in the statement is $\Gamma$ itself.

The inputs include an exact sequence of lattices $N\xrightarrow{f}Y
\xrightarrow{g}M$ with $f$ injective and $g$ surjective, and a locally
constant action on $Y$. The dual torus is embedded with its evaluation
topology, and its elements trivial on $f(N)$ give exactly the centre.
The matrices $m(w)$ of a locally constant lift to the full subgroup act
on the torus through the given action. The root parametrizations have the
weights $f(e_i)$. The label $p=(z,c)$ specifies the factor of $m$ and its
multipliers on these parametrizations. This is a conditional construction
from the label. It does not require its order to be two.

There exists a normalized locally constant lift $l$ of $c$. One action
$\theta$ on the dual group and one split model `A` serve for all such
lifts. The corrected sections induce $\theta$ and preserve the pinning.
Each lift determines a unique central cocycle $t$ pulling back to
$z(\partial l)^{-1}$. The resulting `CoveredLGroup A t` has the extension
and transition laws of `CoveredLGroup.Law`. The unique continuous
homomorphism with formula

$$
(h,w)\longmapsto \big(h j(l(w))^{-1}m(w),w\big)
$$

is a topological embedding onto `B.group`, includes `B.dual` by its
specified matrices and preserves projection. For a second lift $k$,
`MatrixLMapTransition` exhibits a normalized locally constant central
cochain $b$ over $l^{-1}k$ and the unique isomorphism with the given
coordinate formula commuting with the two embeddings. Thus independence
of the lift uses the actual transition in the covered L-group system.
