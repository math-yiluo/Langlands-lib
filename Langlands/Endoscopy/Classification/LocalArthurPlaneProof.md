# The co-tempered calculation at the Arthur plane of SO₃

`localArthurPlane` proves [LocalArthurPlaneStatement](LocalArthurPlane.md) for the local Weil group of every $p$-adic field. The parameter is the [Arthur plane](LocalPlane.md) of the split group $\mathrm{SO}_3$: the standard representation of the Arthur factor $\mathrm{SL}_2$, with trivial action of the Weil group and of the Deligne factor. The calculation is a derived example for Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3): the parameter and character conventions of §§1.5–1.6 (pp. 20–22), the factor interchange of §1.10 (p. 29), the induction hypotheses on pp. 32–33 and p. 97, and the co-tempered comparison of §§5.1 and 5.4 (pp. 97–98, 102–103). The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

The first two conjuncts, that the Arthur plane is not tempered and is co-tempered, are `Index.arthur_not_tempered` and `Index.arthur_coTempered` from [LocalBoundaryProof](LocalBoundaryProof.md). Everything else is proved for an arbitrary [local packet assignment](LocalSystem.md) `L` on an arbitrary Weil group; only `ArthurApplication` uses more than the table at the key $x$ of the Arthur plane.

## The ambient parameter

Write $B$ for the table without coefficient extension and $P = B.P(x)$.

`PacketTable.blocks_of_degree_two`: since the class is not tempered, `presents` gives a block $b$ of $P$ with Arthur dimension $a(b) \neq 1$. The dimensions $\ell(c)\,a(c)$ of all blocks are positive and add up to the standard degree $2$. Hence $a(b) = 2$, $\ell(b) = 1$, and $b$ is the only block.

`PacketTable.single_block`: the expanded multiset consists of the bad blocks, the good family and the duals of the bad blocks. Comparing cardinalities with $\{b\}$ shows that there are no bad blocks and that the good family has one index $j_0$, with block $b$.

`LocalSystem.arthur_block`: the kind of the group of $P$ is `oddSO` by `kind` and `group_eq`. Its points are connected (`Points.connected`), so the subgroup index is $1$.

`PacketTable.planeBlock_two` records the shape `PlaneBlock P 2`. With one index, $A = (\mathbb Z/2)^{\{j_0\}}$ has only the elements $0$ and $z = (1)$. The Arthur element $s_\psi$ is the sum over indices with even Arthur dimension, which is $e_{j_0} = z$. The relation quotient kills $z$ (`GoodFamily.central_zero`), so every $s$ maps to $0$ in the component quotient.

`PacketTable.planeBlock_zero` records the shape `PlaneBlock P 0` of a parameter without blocks: the index set is empty, so $A = 0$, and the index is supplied as $1$.

## The two sides of a split

`PacketTable.plus_minus`: at $s = 0$ every index lies in the positive part, so the positive multiset is all of the blocks and the negative one is empty. At $s = z$ every coordinate is $1$ and the roles are exchanged. There are no bad blocks to add on either side.

`PacketTable.side_two` and `PacketTable.side_zero`: a factor's parameter has as blocks the twist of its multiset (`Factor.twisted`). Twisting by a character keeps the dimension and the Arthur dimension (`twist_dim`, `twist_arthur`), so the twist of $b$ again has $\ell = 1$ and $a = 2$. The factor's parameter equals $B.P$ at the chosen key (`Side.eq`). Its degree is therefore $2$ or $0$, by `degree`.

- In degree $2$ the subgroup index is the row index of the kind (`components`). This is the index in `PlaneBlock _ 2`.
- In degree $0$ the index is $1$ (`PacketTable.pointIndex_of_degree_zero`). If the group is even orthogonal, an index of degree $0$ is the split $\mathrm O_0$, whose group of points has one element by `TrivialEndpoint`. Otherwise the points are connected.

`LocalSystem.arthurShape` combines the two cases. At $s = 0$ the positive side is the twist of the whole parameter and the negative side is empty; at $s = z$ the other way round. Every sign `B.sign x j s` is the character of the occurrence evaluated at the image of $s$, which is $0$, so it equals $1$.

## Swap and signs

`LocalSystem.arthurSigns`. Let $X$ be an Aubert row at $x$ and $\varphi$ its tempered source. The swap gives $\mathrm{swap}(\varphi) = \psi$, and $\mathrm{swap}$ of the [Deligne plane](LocalPlane.md) is $\psi$ by definition. Interchanging the two $\mathrm{SL}_2$ factors twice is the identity on representations, so `swapClass` is an involution (`swapClass_swapClass`). Hence $\varphi$ is the Deligne plane.

`InfinitesimalData.beta_single`: the classes of the only block form a weight string of length $a(b) = 2$. By `WeightString.classes_eq` this is one dual pair and no middle term. `Parameter.DualPairs.pairCount_add` counts one pair, so $\beta_\psi = (-1)^1 = -1$.

The condition `Star` reads $\langle s_\psi, \pi\rangle = \beta_\psi \cdot \mathrm{sign}(\pi)$ at every source occurrence. The image of $s_\psi = z$ in the component quotient is $0$, so the left side is $1$ and `Star` is equivalent to $\mathrm{sign}(\pi) = -1$ for every source occurrence.

## Unweighted traces

`PacketTable.pointDistribution_eq`: if every element of $A$ maps to $0$ in the component quotient, the weighted sum `pointDistribution` is the subgroup index inverse times the plain sum of characters `rawTrace`, at every $s$.

`LocalSystem.arthurTrace` assumes `PointCharacter` at the Arthur plane. For (ECR1) the index is $1$, so the twisted character of the extended representation equals the plain sum of the characters of the packet. For (ECR2), the support restriction `Spectrum.Support` concerns only even orthogonal groups, and the kind here is `oddSO`. So the identity holds for every test. Both sides of every split have the shape `PlaneBlock`, so the same lemma removes all characters. The ambient index is $1$, while the two factors keep their own subgroup indices.

## The application

`LocalSystem.arthurApplication_of` derives `ArthurApplication` from [LocalAubertRangeStatement](LocalAubertRange.md) at $G = \mathrm{SO}_3$ and the co-tempered Arthur plane.

- The statement supplies the factor closure `Closed`.
- Each of the three admissible inputs yields `PointTemperedInput`. The first is that input. For the second, `PointRanges` turns the packet input together with `Supplement` into it. For the third, `Below` and `Early` first give the packet input and the supplement.
- The character conclusion then gives `Prescribed`, `PointCharacter` and multiplicity one.
- `arthurTrace` turns `PointCharacter` into `ArthurTrace`.
- Finally `Normalized` states $\Theta(f) = \beta_\psi\, T(f)$, and $\beta_\psi = -1$ by `arthurSigns`, so $\Theta(f) = -T(f)$.

`localArthurPlane_of` assembles the four parts from any proof of `LocalAubertRangeStatement`, and `localArthurPlane` applies it to `localAubertRange` from [LocalAubertRangeProof](LocalAubertRangeProof.md).
