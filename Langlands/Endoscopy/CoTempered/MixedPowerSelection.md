# The two standard inductions on the power row

`MixedPowerSelectionStatement` supplies the Jacquet selection data for the comparison in [AGIKMS, §7.6, step (c), p. 132](https://arxiv.org/abs/2410.13504v3). It links the assigned `StarPowerRow` to the ordinary or split-plane diagrams in `MixedImageOrders`. It applies to a fixed chain. The sign and multiplicity hypotheses of case (4c) enter the use of those diagrams.

Let $P$ be the pair of smaller presentations, $R$ the maps to the two diagonal rows, and $x,z$ the tempered remainders. Write $d=C.d$, $t=C.t$. Take the Jacquet data $J$ on the common packet table and use the labels, permutation, assigned swap and actual Jacquet operators specified by the row $H$ and the scope system. Assume the following.

* The run uses the permutation of $H$. The duality on the mixed residual packets agrees pointwise with the assigned duality. The tensor names have the prescribed characters.
* The Levi tower holds. A single positive linear representation $X$ of rank $J.\mathrm{rank}(\rho)(d-1)$ has induction operator $I$. At each remainder, `MixedPowerSelection.Columns` lists the parabolic and identifies each standard module with the induction of $X$ and the packet label. Assume `MixedHead.InductionData` for both families, temperance of the ambient diagonal and the specified `Series` comparison.
* Take the scope system at the original inducing group. Assume commutation of $I$ with the derivatives at all higher indices and a `PairOccurrence` segment at each bounded member of this scope with the starting parameter. These are the conclusions needed from the bounded selection on the original chain.

There is a `MixedHead.SelectionData` with the given swap, duality, run, comparison and families, together with `MixedImageOrders.Geometry` on that scope. For any ambient assignment over the given swap, the inputs of its setting for all its laws give `MixedHead.Outer` retaining exactly that assignment. In particular the two rank changes, the block labels on the remainders, the two character identities and commutation at $t+2$ need no separate hypotheses. This does not construct the induction models or the ambient setting inputs.
