# Marked summands in an induction square

`GoodPartSquareStatement` isolates the passage to the smaller maximal induction in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 7.1.1, pp. 119–120. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. This finite argument makes explicit the role of exchanging the two GL inductions in the application. It also works for other pairs of presentations.

Fix [realized induction data](../Classification/LocalIntertwining.md) $N,M$ over the larger and smaller residual packets, respectively. Fix a marked summand $j$ of the larger induction and a smaller residual occurrence $k$. The following are inputs.

* The larger horizontal induction $H$ counts the actual summands of $N$ on packet classes. The vertical class $T$ at $k$ contains the inducing label of $j$.
* The two routes from $k$ give the same class. In `InductionSquare` this means $\sum_x T(x)H(x)=\sum_s I(M(k,s))$, with $x$ ranging over the support of $T$ and $s$ over the smaller summands at $k$. The coefficients of $T$ and $H$ are natural numbers inside $\mathbb C$. The intended identity comes from transitivity and exchange of GL factors on the Grothendieck group.
* Nonzero coefficients of the ambient vertical induction $I$ between packet labels preserve the [pairing on matching generators](GoodPart.md).

There is a summand at the specified $k$ whose ambient vertical induction contains the marked larger class. Its ambient and inducing pairings agree with the original ones on matching generators, and its representative embeds into the actual induced representation at $k$. This statement assumes the class identity and the ambient compatibility. It requires neither an injective packet pairing nor a choice of matched ambient occurrence.
