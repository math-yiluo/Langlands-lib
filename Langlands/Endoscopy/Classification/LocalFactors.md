# Co-temperedness and degree of twisted factors

In the proof of AGIKMS Theorem 5.4.1 one applies the co-tempered construction on the two classical factors with parameters $\psi_+\otimes\eta_+$ and $\psi_-\otimes\eta_-$. The bound in Hypothesis 5.1.1 is inclusive. For instance, the positive side at the zero representative has the full degree. `LocalFactorsStatement` isolates the parameter calculations needed to use that bound in a [local packet table](LocalPackets.md).

## The two block comparisons

Fix a table `B` over a coefficient field tag `K`. At any two indices $G,H$ with this tag, `WeilTwists` asks for a multiplicative equivalence of the Weil groups, a Weil character $\chi$ and a linear change of basis from the space of a block $b$ at $G$ to that of its twist by $\eta$ at $H$. Under those identifications the twisted action at $(w,d,a)$ must be $\chi(w)$ times the original one. This condition is imposed for every admissible conjugate-self-dual $\eta$ and every block. It only asks for existence of the character. It does not identify $\chi$ under reciprocity or impose continuity on the equivalence.

`DeligneTwist` asks only for equality of the corresponding traces at $(1,d,1)$, for all $d\in\mathrm{SL}_2(\mathbb C)$. The first assertion derives this from `WeilTwists`. The table's dimension conditions alone do not specify the Deligne action of a twisted block.

## Detecting the Deligne action

The second assertion takes `B.Presents x` at one key. It equates co-temperedness of the given class with `B.TrivialDeligneBlocks x`, triviality of the Deligne action on every block in the multiset, including the paired part. `Presents` gives an equality of traces. To see why this suffices, take $t=\operatorname{diag}(i,-i)$ in the Deligne group. In any complex representation with $T$ the image of $t$, the complementary projector

$$1-\tfrac14(1+T+T^2+T^3)$$

has nonnegative integral trace, additive under character addition. It vanishes exactly when $T=1$. Conjugation by $t$ negates each root parameter, so killing $t$ kills both root subgroups and hence the whole group. Exchanging the two special linear factors preserves the parity and determinant conditions defining `Index.Param`. This explains the equivalence for the class defined by exchange.

## Ordered factors

For every assignment of transfers and every full representative $s$, take the keys $y,z$ of the chosen positive and negative twisted factors in that order. The last assertion gives

$$\deg y+\deg z=\deg x.$$

If the image of $s$ in the full component quotient is nonzero both degrees are strictly smaller. These are consequences of the multiset partition and the dimension comparison under twists, as in [strict descent](../Generic/DescentProof.md). If all keys satisfy `Presents` and `DeligneTwist` holds, co-temperedness at $x$ passes to both $y$ and $z$, including when their degrees are zero or equal to $\deg x$. The statement concerns the chosen parameters. It does not supply a realization of the table or assert any distributional transfer.

## Source

This is a derived statement for the endoscopic split of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See §§1.5–1.6, pp. 20–22, §1.10, p. 29, Hypothesis 5.1.1, p. 97, and Theorem 5.4.1, pp. 102–103. The trace test is a way of using the matrix presentation available in the table.
