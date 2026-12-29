# The shifted compact Casimir on the smooth compact types

Fix a linear real reductive group $G$ with maximal compact subgroup $K$. Take a
basis $Y$ of the real Lie algebra that is orthonormal for `lieTraceForm` and
adapted to the Cartan decomposition as in `InfinitesimalBound.IsAdapted`. Its
signs $s_a$ are $-1$ on the compact directions and $1$ on the others. Such a
basis exists by `InfinitesimalBound.IsAdapted.exists`. Set $w_a=(1-s_a)/2$.
With the convention of `RealReductiveGroup.casimir`, the element used here is

$$
z=1-\sum_a w_a (1\otimes Y_a)^2\quad\text{in } U(\mathfrak g_{\mathbb C}).
$$

`CompactCasimirStatement` concerns any unitary admissible Hilbert representation
of $G$. Give its $K$-finite vectors their semisimple module structure over the
complex group algebra of $K$, with canonical isotypic projections satisfying
`IsBlockFamily`. For example, these are the data in `KTypeTraceStatement`.
The statement gives real numbers $c_i\ge 1$ indexed by the blocks. On the image
of block $i$ in the smooth vectors, the enveloping action of $z$ in the
exponential chart is multiplication by $c_i$.

This is an auxiliary result for the rapid estimates in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.1.2, pp. 470–471,
(2). The shift by one retains a nonzero weight even on the trivial type. The
choice of $z$ is independent of the representation, so its powers can serve
as a common differential operator in `FiniteSobolevBound`. The scalar action
follows from compact equivariance and commutation with all compact intertwiners.
The bound follows from infinitesimal unitarity. This statement does not estimate
the intertwining matrices of a weighted character.
