# Residual test functions for parabolic descent

`OutsideRestrictionStatement` supplies restriction and decomposition results for [the Levi value at the shifted origin](OutsideDescent.md). The underlying packet extension is that of Arthur, *The Endoscopic Classification of Representations*, §1.5, and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §2.5. The treatment of even orthogonal fibres follows the convention of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Remark 1.6.2, pp. 22–23.

Let $L$ be the group at the bounded residual key of a positive presentation and fix a presentation of its connected component group. For a test on the specified identity subgroup, `zeroTest` denotes extension by zero to $L$. For a map $c$ on the subgroup, `ReadsFixed` requires the [inducing row](InducingRow.md) to satisfy the fibre trace identity `ReadsResidual` on the zero extensions of all $c$-invariant tests.

* If the subgroup is the whole group, the whole row satisfies this requirement for the identity map. This includes the trivial group at the endpoint when realized with the whole subgroup.
* At positive even orthogonal degree, assume regular Haar measure and the determinant action on the packet. There exists an inducing row satisfying this requirement for every choice of reflection, using its conjugation action.

With the parabolic coordinates and admissible linear factor of [the descent calculation](OutsideDescent.md), suppose a row satisfies `ReadsFixed` for $c$. Assume [endoscopic tensor values](LateTransferValues.md) at the residual Arthur representative exist for the zero extensions of the $c$-invariant tests. Then each target test whose constant term is invariant under $c$ in its residual coordinate admits a Levi value. The assertion leaves this invariance and bounded test matching explicit.
