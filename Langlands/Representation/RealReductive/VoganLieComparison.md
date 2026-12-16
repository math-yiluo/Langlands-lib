# Comparison on restriction of a free Lie algebra resolution

For an injection $j:Q\to L$ of finite dimensional complex Lie algebras,
restrict a `VoganLieResolution` $C$ of $V$ to $Q$. A `Comparison` supplies
an auxiliary sequence with maps $d'_n$, augmentation onto $N$ and a map
$Z$ back to $C$ commuting with the differentials in positive degree.
There is a $Q$-linear $s:V\to N$ such that applying $Z$ to any lift of
$s(v)$ gives a lift of $v$. Only the inclusions of kernels into images
are imposed on the auxiliary sequence.

This is an internal version of the projective resolution comparison argument.
`lift_into_range` applies `VoganLieFree.lift_restriction` to the surjection
onto the invariant range of a map. `Comparison.identityAt` proves by induction
that in each degree $n$ one can find $Q$-maps satisfying

$$1=Zr+d_{n+1}h+td_n,\qquad r(\mathrm{im}\,d_{n+1})\subseteq\mathrm{im}\,d'_{n+1}.$$

In degree zero lift the augmented map given by $s$, then lift the difference
from the identity through $d_1$. At the next step lift $r d_{n+1}$ through
$d'_{n+1}$ to get the new $r$. Take the old $h$ as the new $t$. The preceding
identity and $d_n d_{n+1}=0$ put the remaining difference in the kernel
of $d_{n+1}$, so it lifts through $d_{n+2}$.

For a subalgebra $A\le j(Q)$ and a linear form $\chi$, suppose every
$(A,\chi)$-covariant functional kills $Z$. Applying a cocycle $f$ to the
identity leaves just $(f t)d_n$. Since $t$ commutes with $A$, this is a
coboundary. This proves `Comparison.acyclic` in all degrees.
