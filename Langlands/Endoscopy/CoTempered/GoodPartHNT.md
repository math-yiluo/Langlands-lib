# A marked highly non-tempered summand after deletion

`GoodPartHNTStatement` expands the choice of the corresponding summand in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 7.1.1, pp. 119–120, using Definition 6.4.1 and the inputs of Lemma 6.4.2 on pp. 109–110. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Data on the two inductions

Take two actual [realizations](../Classification/LocalIntertwining.md) of inductions on one packet table and the [standard module criteria](HighlyNonTempered.md) `ExistenceInputs` for both with the same $\rho,a,b$. The larger induction has a marked occurrence $j$. Fix the smaller inducing occurrence $k$. Their inducing standard data are $(m+P,\tau_0)$ and $(m,\tau_1)$, respectively. Here $P$ is the common multisegment added by the discarded GL representation. The marked larger summand has the specified highly non-tempered standard data, with tempered residual term $d$ in the packet at $z$.

The following inputs separate the actions of parabolic induction at the two levels.

* At the tempered level the group at $z$ has a `TemperedSubset`, and $V$ gives a [branching identity](../Packet/Branching.md) from the packet at $z'$ to this packet with natural coefficients and a map preserving the generators of matching blocks. An [induction square](GoodPartSquare.md) starts at $\tau_1$. Its first route uses a vertical class $T$ containing $\tau_0$ and a horizontal induction $H$ containing all the `HNTTempered` choices over $\tau_0$. Its second route lists packet occurrences $L(i)$ satisfying `HNTTempered` over $\tau_1$ and applies $V$. The intended horizontal operation is induction by the central segment for odd $b$ and the identity for even $b$.
* At the full level $A$ assigns a larger irreducible class to every summand over $k$. The resulting sum of classes equals the sum over the larger inducing occurrence of $j$. Whenever such classes agree, the ambient pairings agree on matching generators. Standard data of a smaller summand with residual class $c$ lift by adding $P$ and replacing $c$ by $d$ when $V(c,d)\ne0$. These are the exchange, pairing and standard module hypotheses for the application to irreducible induction by the other-type GL part.

## Conclusion

The result selects a smaller residual occurrence $c$ with coefficient one at $d$ and a smaller summand $s$ over $k$ mapping to the marked class. It supplies `HNTTempered` at $c$, the full standard datum, `IsHighlyNonTempered`, and a split embedding into the smaller induction. [Pairings](GoodPart.md) agree on matching generators for the ambient, inducing and tempered residual occurrences. The residual comparison includes the character needed when $b$ is odd.
