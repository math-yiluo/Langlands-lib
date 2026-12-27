# Matrix embedding of a unitary dual Levi

In the unitary Levi decomposition of AGIKMS §1.7, each GL factor is a
restriction of scalars. Its complex dual has two GL coordinates exchanged
by the nontrivial Galois element. `UnitaryDualBlocks` collects these pairs
and a middle general linear group in either parity. `unitaryDualMatrix`
embeds them in the ambient complex general linear group. `unitaryLevel_fits`
identifies the lattice action in `ClassicalTits.Unitary.level` as negative
reversal.

Write $C(a)$ for the block diagonal matrix of the first GL family, indexed by
the labelled slots of `SplitBC.LeviBlocks.Cell`. On these slots put
$D_{ss}=(-1)^{i(s)}$, where $i(s)$ is the zero-based ambient position.
For the second family $a'$ and the residual matrix $g$, the three groups of
slots carry

$$
 C(a),\qquad g,\qquad D\,C((a')^{-1})^{t}D.
$$

`cellEquiv` places the last group in reversed ambient coordinates. The two
sign matrices cancel in multiplication, so the formula defines a homomorphism.
Continuity follows from continuity on each of the three groups of entries
and the same formula applied to inverses. A nonzero entry forces equality
of cut labels. The difference of the corresponding axes then pairs trivially
with the split center by the type A coroot condition. This proves the
restricted weight assertion `unitaryDualMatrix_blocks`.

`theta_unitaryDualMatrix` checks the action of the pinned automorphism
`Parameter.UnitaryExtension.theta`, using its matrix formula
`Real.TemperedParameter.theta_matrix`. Inverse transpose and reversal exchange
the outer groups of slots. The signs cancel in the first group and give the
two factors of $D$ in the last, since reversing both indices preserves the
product of their signs. In the middle, shifting both indices by the number
of slots on the left also preserves this product. The action is thus exactly
`unitaryExchange`. Reading off the first and middle blocks, then the first
blocks after applying the automorphism, proves injectivity. These are matrix
identities independent of any local correspondence.
