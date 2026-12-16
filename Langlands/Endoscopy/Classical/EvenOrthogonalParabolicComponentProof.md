# Components of standard even orthogonal parabolics

`Langlands.Endoscopy.EvenOrthogonal.parabolicComponentStatement` proves
[`ParabolicComponentStatement`](EvenOrthogonalParabolicStatement.md) for every
field $F$ of characteristic zero, $m\ge 0$, $d\in F^\times$ and
[standard flag](EvenOrthogonalParabolic.md) in dimension $2(m+1)$.
Write $G$ for the full orthogonal group on field points and $G^\circ$ for
its determinant-one subgroup. The components below are determinant fibres.

The extension rule comes from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §§1.1–1.2, pp. 16–17 (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The authors work over a local field. The argument here uses only the algebraic
conditions on field points. In particular, the stability of $P^\circ$ under
the simultaneous normalizer $T$ of the standard torus $T^\circ$ and Borel
determines how **both** $P^\circ$ and $M^\circ$ extend.

## Testing stability by reflection

By [`pairNormalizerStatement`](EvenOrthogonalPairNormalizer.md),
$T\cap G^\circ=T^\circ$ and $T=T^\circ\sqcup T^\circ\epsilon$.
A subgroup $H$ containing $T^\circ$ is already normalized by $T^\circ$.
Thus $T$ normalizes $H$ exactly when $\epsilon$ does (`pair_normalizes_iff`).
The [standard flag theorem](EvenOrthogonalStandardFlagProof.md) and the
definitions give

$$T^\circ\le M^\circ(s)\le P^\circ(s)\le G^\circ.$$

Conjugation by $\epsilon$ carries the two stabilizers to those of
$\operatorname{flip}(s)$. The same theorem gives equality of the two
parabolic stabilizers precisely when the flag has no wing or its last
common cut is $m$. This is therefore the stability criterion. In the first
case the flip fixes the flag. In the second case erasing the wing preserves
the connected Levi for each of the two flags, and the erased flags agree.
Consequently $T$ normalizes $M^\circ(s)$ in both stable cases.

## The two extensions

For $T^\circ\le H\le G^\circ$ normalized by $T$, `join_components` applies
`Subgroup.coe_mul_of_right_le_normalizer_left` to write each element of
$H\vee T$ as $ht$ with $h\in H$, $t\in T$. Every such product belongs
to the join. If $ht\in G^\circ$, cancellation gives $t\in T\cap G^\circ$
and hence $t\in H$. This proves $(H\vee T)\cap G^\circ=H$. The two cases
$t=u$ and $t=u\epsilon$ with $u\in T^\circ$ put the product in $H$ or
$H\epsilon$, respectively. Both cosets lie in the join since it contains
$H$ and $\epsilon$. They are disjoint by
[`det_epsilon`](EvenOrthogonalComponentProof.md).

Applying this argument to the two stabilizers gives, in the stable case,

$$P=P^\circ T=P^\circ\sqcup P^\circ\epsilon,\qquad
  M=M^\circ T=M^\circ\sqcup M^\circ\epsilon.$$

In the unstable case `StandardFlag.extend` returns the original subgroups
$P=P^\circ$ and $M=M^\circ$. Both exclude $\epsilon$ because its determinant
is $-1$. The inclusion $M\le P$ follows from $M^\circ\le P^\circ$ directly
in this case and by monotonicity of the join in the stable case.
