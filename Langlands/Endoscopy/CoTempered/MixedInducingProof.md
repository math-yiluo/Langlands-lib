# Proof: the smaller inducing A-parameter of case (c)

`mixedInducing` proves [`MixedInducingStatement`](MixedInducing.md). This is the description of the inducing A-parameter $\psi_0'$ of the smaller data in case (c) of Lemma 7.2.3. It comes from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3), §7.6. The Lean proof follows the outline on the statement's page. One step takes a different route: boundedness of the block-diagonal sum on the Weil group comes from its trace identity with $\psi_0$, not from a separate boundedness argument for every class $\rho_b$. Below, $M$ is the multiset `swap (MixedShift.replacement c.X C dual hρ hg).blocks.residual` of swapped residual blocks of the replacement, and `mv` is the coordinate isomorphism `((c.T.field.atRank P.change.same).atRank P.p.same).move`.

## The multiset of blocks

`residual_shape` proves the identity of multisets in conjunct (2). Read with natural-number lengths, $M$ is
$$\{(b,1,l) : (b,l)\in \texttt{MixedGamma.base C},\ l>0\} + \{(\rho_1, 2, d-1)\}.$$
The removed blocks of `StarChain.mixed` are `JacquetBlocks.removedA C.ρ C.d C.t C.m`. The lower blocks are the $m-2$ copies of $(\rho_1, d-2)$ when $d>2$, and none when $d = 2$; in both cases they are the copies of positive length. Since every length in `c.X.φ₀` is positive (`StarCaseRealization.length_pos`), `MixedGamma.base C` filtered to positive lengths equals the replacement's blocks `φ - removed + lower`. Unfolding `MixedReplacement.blocks` and `swap` then gives the identity. The swapped mixed block has length `(C.d - 2) + 1 = C.d - 1`, which uses `2 ≤ C.d` (`C.hd`). The hypothesis `1 < C.m` comes from `C.CaseC`. `residual_classes` shows that the Weil class of every element of $M$ is the class of a block of `c.X.φ₀`, so the catalog identification applies to it.

## The A-representation ψ₀

`B.Presents P.p.residual` supplies an A-representation $\psi$ in the class `P.p.residual.ψ`. Its trace is the sum of the traces of the catalog blocks `(B.P P.p.residual).blocks`. `move_A` transports $\psi$ along `mv` to an A-representation $\psi_0$ on `weilSubgroup c.X.D.factors.F c.X.D.factors.E`, with $\psi_0((\mathrm{mv}\,w, d), a) = \psi((w,d),a)$. This gives conjunct (1).

By `P.inducing` the catalog blocks are the images of $M$ under `I.block`. The catalog identification therefore gives, at every element $t$ of the source group,
$$\operatorname{tr}\psi_0(t) = \sum_{(b,l,m)\in M} \operatorname{tr}\bigl(\rho_b\boxtimes S_l\boxtimes S_m\bigr)(t),$$
with the blocks `arthurBlock (ρ b) l m`. Every point of the source group has the form $((\mathrm{mv}\,w, d), a)$ because `mv` is surjective. By `P.degree` and `MixedReplacement.degree`, the degrees $\dim\rho_b\cdot l\cdot m$ of these blocks sum to `P.p.residual.G.degree`.

## Conjugacy to the block-diagonal sum

`blocks_of_trace` turns these two facts into conjunct (2). It is stated for an arbitrary multiset of labels with a dimension function. It lists the multiset as $j\mapsto (b_j, a_j, e_j)$ on `Fin r` (`enumerate`). It chooses an enumeration `σ` of the coordinates of the block-diagonal sum by `Fintype.equivOfCardEq`; the degree identity gives the cardinality. Then it compares $\psi_0$ with the block-diagonal sum.

- `blockPlus` shows that the block-diagonal sum of the blocks $\rho_{b_j}\boxtimes S_{a_j}\boxtimes S_{e_j}$, read through `σ`, is a representation in `GlobalGL.PlusRep`. On the Weil group it is the direct sum of the Weil parts $\rho_{b_j}|_{W}\otimes 1_{a_j}\otimes 1_{e_j}$. This direct sum is continuous and semisimple by `directSumL` and `tensorL` (`weil_blockHom`). Its entries on the two copies of $\mathrm{SL}_2$ are polynomial, because those of the Arthur factors are (`algebraic_blockHom`). Its trace is the sum of the traces of the blocks (`trace_blockHom`).
- `conj_of_trace` shows that the block-diagonal sum is conjugate to $\psi_0$. Restricted to the Weil–Deligne group (`restrictL`), both are L-representations with equal traces. Complete reducibility of L-representations (`completeReducibility`, first part) and `equiv_of_character_eq` in `Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity` give an intertwining matrix (`conjugateL`). Conjugation preserves relative compactness of the image on the Weil group (`bounded_of_conj`). The block-diagonal sum is therefore bounded on the Weil group, since $\psi_0$ is, and so it is an A-representation. Complete reducibility of A-representations (second part) and the same character theorem then give the matrix `g` (`conjugateA`).

The listing $j\mapsto(b_j, a_j, e_j)$ maps onto $M$, so with `residual_shape` it satisfies the multiset identity of conjunct (2).

## The single swapped block

For conjunct (3), `single_block` builds the A-representation `GlobalGL.blockRep 2 (tensorL (ρ C.ρ) (deligneFactor (C.d - 1)))` of degree $\dim\rho_1\cdot(d-1)\cdot 2$. Here `deligneFactor n` is $S_n$ placed on the Deligne factor. Its matrices agree entrywise, under `blockEquiv`, with `arthurBlock (ρ C.ρ) (C.d - 1).toPNat' 2`, because `ρ C.ρ` is trivial on the Deligne $\mathrm{SL}_2$ (`weil_only`). So the identity matrix gives the simultaneous conjugacy. Its boundedness on the Weil group follows from that of `ρ C.ρ` by `boundedOnWeil_tensor`. `bounded_of_catalog` proves that `ρ C.ρ` is bounded. The class `C.ρ` occurs in `c.X.φ₀` (`C.mem`), so the catalog identification at $(\rho_1, 1, 1)$ and $a = 1$ shows that `ρ C.ρ` has the Weil–Deligne character of the transported catalog block `I.block (C.ρ, 1, 1)`. The dimensions agree by `I.dim`. As in `conj_of_trace`, the two are conjugate as L-representations, and the bound of the A-representation passes to `ρ C.ρ`.
