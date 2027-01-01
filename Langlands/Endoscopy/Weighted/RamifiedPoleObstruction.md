# Inertia obstructs integral diagonalization

This is a local argument for the order-one case in Halleck-Dubé, Lemma 16.20, pp. 158–159. `modelDiagonalizers` intersects the geometric diagonalizers of a rational Lie element at the specified toral point with the points of the Levi model over the geometric valuation ring.

Assume a regular toral point has one exceptional pair of valuation $1/2$ and fix its positive representative in the pinning. `modelDiagonalizers_empty` uses an inertia element moving the exceptional value. The defect of a diagonalizer acts on coroots by its Weyl permutation, as follows by pairing with characters. The calculation of the exceptional image in `PairDefectAction` then shows that the defect negates the exceptional coroot. Here inertia acts trivially on the pinned indices.

For an integral diagonalizer the defect has $p$-power decay by `InertiaDefectPower`. The root datum hypotheses give odd characteristic. Conjugation by the defect interchanges the values of the coroot and its negative at each unit. The square belongs to the closed centralizer of each value, so the odd-power limit puts the defect itself in that centralizer. Equality of the two cocharacter evaluations would give $2=-2$ in the integer pairing with the exceptional root.

`RamifiedPoleTarget.decompose_pole` applies this obstruction to the finite-stage decomposition of `RamifiedRootLattice` for an integral source. A zero residue parameter would give an integral diagonalizer after removing the left torus factor, which fixes the diagonal target. The nonzero residue lift divided by the uniformizer gives a parameter of normalized stage order $-1$.
