# Simultaneous cancellation on equality hyperplanes

This is a version of the transposition argument for interval sums in Mœglin and Waldspurger (1989, §III.2) that allows equality pairs with a common endpoint. Write $P_0$ for `coordinateDifferenceProduct Z 0` and $P_1$ for `coordinateDifferenceProduct S 1`. The former is the product of the selected equalities and the latter clears the selected difference-one poles.

`HasPermutationCancellation` assumes that $Z$ contains no reversed pair of any of its members, that the summation set is stable under right multiplication by each corresponding transposition, and that the terms change sign under this pairing on the equality away from $P_1=0$. It also assumes that $P_1$ times the sum has a holomorphic extension $H$ on the domain. The terms take values in a complete complex normed space.

On an open domain, `exists_quotient` produces a holomorphic $D$ with $P_0 D=P_1\sum_w f_w$ wherever $P_1\ne0$. The proof uses `clearedPermutationSum_eq_zero_of_swap` to show that $H$ vanishes on every selected equality. For two different pairs there is a coordinate of the first pair absent in the second. A signed unit vector in that coordinate gives first difference one and second difference zero. Thus `exists_differentiableOn_smul_eq_of_vanishes_on_hyperplanes` divides $H$ by the full product $P_0$.

`exists_restriction` applies this conclusion to a complex differentiable slice $\gamma$ into the domain. If $P_0(\gamma)Q=P_1(\gamma)T$ with $T$ complex differentiable, then $T(D\circ\gamma)$ extends $Q\sum_w f_w(\gamma)$ from the points with $P_1(\gamma)\ne0$. Here $Q$ can encode the remaining poles and $T$ the excess zeros. The comparison of restricted products is a hypothesis.
