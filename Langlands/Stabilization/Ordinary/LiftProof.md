# Realizing geometric Hecke tests by ordinary transfer tensors

`Langlands.Stabilization.Ordinary.RealizedTests.lift` proves `LiftStatement`
of `Ordinary.RealizedTests`. Assume the finite set of places contains all
infinite places, the central translations preserve the height domain, and
the prescribed archimedean compact subgroup is compatible with the transfer
levels. Every element of the geometric Hecke space then lies in the range
of the geometric evaluation map on ordinary transfer tensors.

## One component

Restrict the test to one component of the height domain. The inverse image of
a compact set of representatives under the closed component inclusion is
compact. The central translates in the support condition preserve labels, so
this inverse image supplies representatives on the chosen component. Apply
`LiftHeight` to extend the function to its full product of local groups. The
extension $g$ satisfies the same character rule and has compact
representatives for its nonzero values. Its restriction is the original
component function.

Use `LiftCells` to choose finite right periods $H_v$ and put $H_v$ equal to
the whole group at every infinite place. The product $H$ is open. The cells
are the central saturations of the cosets $xH$. The argument of
`Geometric.HeckePeriods.mem_of_cells` reduces range membership to the
restriction of $g$ to each cell. Indeed, these cells are disjoint or equal,
and finitely many cover the compact representatives. The subspace used here
is the inverse image of the realization range under restriction to the height
domain of this component and extension by zero on the other components.

## One cell

A cell where $g$ vanishes contributes zero. Otherwise take $x$ in that cell
with $g(x)\ne0$. Form one elementary tensor using the joint archimedean
slice from `LiftInfinity` with finite entries fixed at $x$, and the local
tests from `LiftCells` normalized at the finite entries of $x$. The evaluation
formula of `Ordinary.RealizedTests` gives the product of the slice and these
finite tests. On $xH$ each finite factor is one. Simultaneous finite right
invariance of $g$ gives equality there, and central equivariance extends the
equality to the entire cell. Conversely, if the product is nonzero, each
finite entry belongs to the corresponding local central saturation. Combining
the local central elements puts the point in the cell, since the archimedean
coordinates are unrestricted in $H$.

Extend the joint test by zero off its archimedean label. This already
separates all the components. In fact, lift two tuples to global indices by
surjectivity. Agreement at infinity implies equality of these indices by
injectivity for the set consisting of the infinite places alone. Finally,
the set of component tuples is finite by surjectivity from the finite global
index set. Summing their restrictions extended by zero proves the result.
