# Stability of selected ambient root spaces

`ClosedRoots` describes a set of ambient roots disjoint from the subgroup
roots and closed under adding one subgroup root whenever the sum is a root.
The corresponding `rootSpace` consists of vectors with zero toral part
supported on the selected roots.

Use the prime and rank bounds `WaldspurgerGood N (ringChar k)` and
`Module.finrank ℤ D.X ≤ N`. Assume a normalized ambient chart
`C₀.NormalizedBy W` and a compatible subgroup chart `C₀.Restricts C h j`.
Then `ClosedRoots.lie` proves stability under the subgroup Lie algebra. Toral
brackets act by scalars. Opposite roots cannot occur by disjointness and
symmetry of the subgroup roots. The other root brackets either vanish or
land in a root line indexed by a sum. This proves the claim by expanding
both vectors in the charts.

`ClosedRoots.act_root` upgrades the Lie calculation to a group calculation.
Write $A(g)$ for the restricted ambient adjoint action and $V$ for the
selected root space. Every translate $A(g)V$ is stable under the ambient
coroots since conjugating a coroot back gives a vector of the subgroup Lie
algebra. Apply `CorootStable.toral` and `CorootStable.project` to the image
of an individual selected root vector $e_a$ in this translate. Its toral
projection pulls back to a vector in both $V$ and the subgroup Lie algebra,
so is zero. For an excluded index $b$, the pullback of the $b$ projection
has zero $b$ coordinate. Equivalently,

$$ A(g)_{ba} A(g^{-1})_{bb} = 0. $$

`zero_of_product` gives $A(g)_{ba}=0$ for every $g$. The use of regular
functions here avoids inferring group stability from Lie stability alone
in positive characteristic.
