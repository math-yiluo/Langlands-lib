# Spherical recursion for the tame cover

`kpCover_recursion` establishes the simple-reflection recursion for the tame
Kazhdan–Patterson model. The two inputs to `recursion_of_torus` come from the
torus cocycle and the tame Hilbert symbol.

For adjacent indices $i,j$, `kpRootCommutator` is the quotient of the two
cocycle values for a diagonal supported at $i$ with entry $u$ and the root
diagonal with entries $-x^{-1},x$. The two torus pairing formulas from
`KPSphericalRankOne` reduce this quotient to $H(u,x)$ since $-1$ and $u$ are
units. This computation gives `kpRootCommutator_eq` for either Hilbert symbol
convention. When $n$ does not divide the order of $x$, tame orthogonality and
skew symmetry give a unit with $H(u,x)\ne1$. The central extension product
formula realizes the quotient as the coefficient of the commutator of the
lifts, and faithfulness makes its character value nontrivial. This proves
`kpCover_rootObstruction`.

Finally, `sectionMap_diagonalUnits_pow_comm` gives commutation of lattice
lifts with every lift of a diagonal. Together these results supply the shell
conditions used in the spherical recursion for the comparison of spherical
functions in Kazhdan–Patterson (1986), §3.
