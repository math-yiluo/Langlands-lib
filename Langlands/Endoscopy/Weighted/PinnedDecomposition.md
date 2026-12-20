# Decomposition in the chosen finite pinned chart

`PinnedDecompositionStatement` specializes the rational group factorization of
Waldspurger, *Endoscopie et lemme fondamental pondéré tordu*, §4.2, pp. 141–142,
to the hyperspecial Levi data of §2.1, p. 122. It also gives the fixed group
input used in §4.3, p. 142. It assumes `ChartOrderBound` for this choice of
pinning. Existence of `PinnedField` is a separate assertion of
`FinitePinnedChartStatement`.

For any such field $E$, `PinnedField.Overgroup` is $G(E)\rtimes\langle\theta\rangle$.
It has the product of the usual point topology over the finite extension and
the discrete component topology. The chart sends $x\dot\delta$ to
$(x\dot t^{-1},\theta)$, extending $x$ from $F$ to $E$. Compactness means
compact closure of the cyclic group in this chart. The ordinary rational group
embeds as a closed subgroup and its left and right translations agree with
multiplication on the corresponding sides of the chart.

`IsLeviDecomposition` asserts existence and uniqueness of the commuting
factorization $\delta=g\xi$ for a compact point, with $g$ rational and
topologically unipotent and $\xi$ rational of order prime to the residue
characteristic. It gives conjugation of the two factors and the intersection
formula for the full stabilizer. If the original rational coordinate comes
from $M(F)$, so do $g$ and the coordinate of $\xi$. The twisted unit consists
of compact points and its factors belong to the ordinary and twisted units,
respectively.

The action of any twisted point on $G(F)$ comes from the indicated algebraic
automorphism, integral for a point in the twisted unit. A prime-to-residue-
characteristic point of that unit whose coordinate lies in the Levi admits
a `CentralizerPoint`, including its integral Levi coordinate and a smooth
affine representative of the fixed subgroup. The logarithm in the connected
centralizer is treated separately in `JordanLogarithmStatement`.
