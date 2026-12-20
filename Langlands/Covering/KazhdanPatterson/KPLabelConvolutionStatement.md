# A single covering convolution for a labelled test

`KPLabelConvolutionStatement` concerns the covering operator in `KPRankTwoRegularCutoffStatement` before the outside word and cutoff are applied. It uses twist zero, rank two and any nonzero covering degree. Let $V$ be nonempty with tame complement. Choose local splitting data and Haar measures on the selected covers, on the pure archimedean subgroup and on the finite adelic cover. For an anti-genuine manifold test $b$ and anti-genuine Schwartz–Bruhat factors $u_v$ at the selected places, the assertion gives one continuous, compactly supported anti-genuine function $k$ on the whole adelic cover. Its pullback under multiplication of the two pure subgroups is

$$
 k(gy)= b(g)\,\operatorname{finiteCoverTensor}(D,\epsilon^{-1},t)(y),
 \qquad t=\operatorname{kpJointFiniteCover}(C,V,u).
$$

Here $t$ extends the selected functions by the outside units. The two subgroups share the coefficient group. Their product map may have nontrivial kernel.

For every finite right invariant automorphic measure and every label space $M$, extend the following operator on $M$ by zero. First project to the outside level, then apply the integrated archimedean test and the finite test product in the specified list order. Under the stated norm and continuity hypotheses the resulting operator sends $x$ to

$$
 c\,\operatorname{kpTraceCoverIntegral}(k)(P_M x).
$$

The positive number $c$ is `jointCoverMass` times `ProductAssembly.scale` for `coverAssembly` and the covering Haar measure. The first factor uses probability on the outside levels. The second compares product Haar on the two pure subgroups with covering Haar. Both are independent of the tests and label. This formulation combines the product coordinates of `KPJointCoverIntegral` with the right projection of `KPLabelRestrictedActionStatement` for a linear archimedean test. It imposes no orbital match or restriction to convolution squares.
