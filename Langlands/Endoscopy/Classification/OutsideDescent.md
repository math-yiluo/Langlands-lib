# Computing the shifted value by parabolic descent

Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 43–45, (1.5.1)–(1.5.2), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §2.5, pp. 32–33, describe the extension of local packets by induction. `OutsideDescentStatement` derives a criterion for computing the contribution of those inductions at the shifted origin in the late comparisons of Arthur §7.4 and Mok §8.4.

Take the [full induction data](OutsideInduced.md) in the extension range with [coordinates](InductionCoordinates.md) for the product of the general linear factors and the connected residual group. Use product Haar measure on this Levi. Assume [principal coverage](OutsidePrincipal.md) and the two [point-normalized character relations](LocalIndex.md) at the bounded residual key. The external tensor $A$ of the general linear inducing models and all full inductions $I_j$ of the [connected row](InducingRow.md) are admissible.

`ReadsResidual` requires that the sum of residual packet traces over the occurrences lying above $j$ equal the trace of the connected member $j$ on the restricted test times the index of the identity subgroup. This uses the actual point index, including in degree zero. `LeviValue` asks for a finite decomposition of the ordinary constant term of $f$ into products of tests $u_k$ and restrictions of residual identity tests $t_k$. Each $t_k$ must satisfy `ReadsResidual` and have a [transfer value](LateTransferValues.md) $d_k$ at the residual Arthur component. Then the value computed from the Levi satisfies

$$
 z = \sum_k \operatorname{tr} A(u_k) d_k = \sum_j \operatorname{tr} I_j(f).
$$

Fix an open subgroup $U$ of the connected target. Suppose a function on identity tests agrees with a fixed nonzero multiple of such a Levi value at every normalized indicator of a compact open subgroup inside $U$ and the identity subgroup. Then it [detects a level](OutsideTensor.md) inside $U$. The existence of the decompositions with these transfer and restriction properties remains an input. In particular, the statement gives no general transfer theorem for enlarged parameters.
