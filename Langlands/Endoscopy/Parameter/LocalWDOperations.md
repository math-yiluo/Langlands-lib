# Operations under the local Weil–Deligne map

`LocalWDOperationsStatement` concerns every prime $p$ and every `PadicField` $F$ over $p$. The universe of the pair's vector space is independent of the field universe. Write $W$ for `localWeilGroup F`, $D_n$ for [`localWDClass F n`](LocalWeilDeligne.md) and $U$ for `parameterForget F`, which retains the isomorphism class of the underlying pair. The input to $D_n$ is a simultaneous conjugacy class of parameters on $W\times\mathrm{SL}_2(\mathbb C)$, with the Deligne $\mathrm{SL}_2$. There is no boundedness condition.

For positive ranks $m,n$, parameters $X$ of rank $m$ and $Y$ of rank $n$, and a continuous character $\chi:W\to\mathbb C^\times$, the five conjuncts express the following compatibilities.

* `IsDualOf` gives $U D_m(X^\vee)=(U D_m(X))^\vee$ for the ordinary linear contragredient. Its monodromy in dual coordinates is $-N^t$.
* `IsRankOneParameterCharacter` identifies $D_1(\mathrm{characterLClass}(\chi))$ with the character line of $\chi$ with zero monodromy, by an isomorphism to a representative of its underlying class.
* `IsTwistOf` gives $U D_m(\chi X)=\chi\otimes U D_m(X)$, where a scalar twist changes the Weil action and preserves monodromy.
* `parameterDeterminant F` of $D_m(X)$ equals `determinantLClass X` as a homomorphism $W\to\mathbb C^\times$.
* $U D_{mn}(X\otimes Y)=U D_m(X)\otimes U D_n(Y)$ uses [`tensorLClass`](Tensor.md) on the left and [`tensorClass`](../../WeilDeligne/SumsTensor.md) on the right.

This is a derived comparison of the operations in [LClassOperations](LClassOperations.md) and [Tensor](Tensor.md) with the native pair operations. The motivation is the parameter side of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.5 p. 19 and Appendix F.4 (1)–(5) pp. 206–207 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The precise class identities come from restricting a parameter to the graph of the geometric norm diagonal and differentiating its upper unipotent action. Taking duals for the Artin factor convention is a separate operation. These identities require no choice of correspondence with automorphic representations.
