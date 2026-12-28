# A regular chamber direction for the pole coordinate

Let $C$ be the pinned local Levi datum over $F$, with Levi $M$ and
pinned torus $T$. For each geometric root $i$ of $M$, `RootDirection`
consists of a cocharacter of $T$ over $F$ whose dynamic centralizer in
$M$ is the range of $T$, and whose geometric pairing with $i$ is
strictly positive.

`exists_rootDirection` uses the regular cocharacter furnished by
`GaloisPinningData.exists_regularCocharacter`. The Galois action preserves
the base by compatibility of the Levi pinning. The root pairs nontrivially
by regularity. Negating the cocharacter if necessary keeps it regular and
makes this pairing positive. The centralizer is contained in the torus by
geometric regularity and contains it by commutativity.

`RootDirection.radical` places each upper root point in the unipotent
radical over any intermediate field whose fixing subgroup acts trivially
in the pinned quotient. The equivariance of the upper root map and the
positive pairing imply this after extension to the separable closure.
`towerPoint_radical` uses compatibility of coefficient points with base
change and Galois descent of radical membership to return to the
intermediate field.

`RootDirection.integral_lift` lifts the base change of the direction at
any finite unramified stage to the integral Levi model. It first extends
the cocharacter on the torus model and then applies the morphism from
the torus model to the Levi model.

`ToralModel.exists_toralPoleLine` combines these facts with
`upperAt_sub`, `upperAt_pole` and `upperAt_displacement`. At a covering
stage with a diagonalizer, the integral Levi hypothesis and root
valuation at least one give the pole line for any integral kernel-fixed
lift of that root and coefficient-one root maps. This construction is
derived for the one-dimensional affine Springer fibre calculation in
Halleck-Dubé, Lemma 16.21, pp. 159–160. The full support criterion
`ToralPoleLine.mem_iff` additionally uses a split toral target,
integrality of the diagonalized vector and discriminant order two.
