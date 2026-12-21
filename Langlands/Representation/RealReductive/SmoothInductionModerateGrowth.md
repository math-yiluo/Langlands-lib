# Moderate growth on all smooth sections

For a Fréchet representation $π$ of a linear real reductive group, `FrechetRepresentation.HasModerateGrowth R π` requires that for every continuous complex seminorm $p$ there are a natural number $m$ and a continuous complex seminorm $q$ with
$$
p(π(g)x) \le s(g)^m q(x) \qquad (g\in G,\ x\in π.\mathrm{Space}).
$$
Here $s$ is `RealReductiveGroup.algebraicScale`, the maximum of one and the ambient norms of $g$ and $g^{-1}$. A constant factor can be absorbed into $q$. This expresses the moderate growth condition in the smooth category of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.3, printed pp. 17–18 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

`ParabolicPair.hasModerateGrowth_smoothInductionFrechet` proves the condition for the full space of smooth normalized sections with unitary inducing Hilbert data and any complex exponent. Neither connectedness of the group nor irreducibility of the inducing representation is used.

The argument first works with smooth vectors of an arbitrary continuous Hilbert representation. Start with the Hilbert operator bound $D s(g)^m$ from `HilbertAlgebraicGrowth`. For a word of length $n$, `HilbertSmooth.exists_derivative_bound` gives a continuous seminorm with exponent $m+2n$. For the empty word take $D$ times the underlying Hilbert norm. Appending $X$ uses `derivative_append_action` to express the derivative as a sum over a Lie algebra basis. The coefficients are coordinates of $\operatorname{Ad}(g^{-1})X$ and are bounded by the coordinate functional norms times $s(g)^2\|X\|$. Compose the preceding seminorm with the continuous infinitesimal action in each basis direction and sum with these fixed weights.

The topology is induced by the Hilbert coordinates of all derivative words. `HilbertSmooth.exists_seminorm_bound` uses seminorm induction in this topology. Bounds pass to smaller seminorms, positive multiples and sums, taking the larger exponent for a sum since $s\ge1$. Finally, transport $p$ to the smooth Hilbert vectors using the inverse of `smoothInductionHilbertEquiv`, apply the bound and pull $q$ back along the equivalence. Equivariance identifies the translated vector with the translated section.
