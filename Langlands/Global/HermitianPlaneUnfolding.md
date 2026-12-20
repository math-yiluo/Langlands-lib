# Unfolding over the symmetric levels of a Hermitian pairing

Suppose $D$ is a nontrivial finite dimensional rational algebra with
involution $\theta$, every nonzero element is a unit, and the diagonal
coefficients $c_j$ are symmetric units. Let $Q$ denote the extended
pairing on $D^I\times D\times D$ for a finite index set $I$.

`rationalPlaneFiberEquiv` partitions the nonzero rational vectors by the
symmetric value $i=Q(x,x)$. The representative in the hyperbolic plane
uses $b=-i/2$, so $-(b+\theta b)=i$. It is nonzero even for $i=0$.
By `exists_planeIsometry`, each vector in the fiber is the inverse image
of the representative under some rational isometry. `planeTransport`
chooses such an isometry. Two choices for the same vector differ by left
multiplication by an element fixing the representative, and every left
coset occurs exactly once as the vector ranges over the fiber.

Translate `planeIsometryDomain` by these representatives for one level.
The strict domain and disjointness lemmas in `RankinSelberg.UnfoldingMeasure`
give a disjoint union `planeOrbitDomain` meeting each orbit of the rational
stabilizer exactly once under left translation.

`planeThetaMeasure` averages counting measure on nonzero lattice vectors
transformed by inverse isometries over the ambient domain. As in
`HermitianOrbitDomain`, the coset decomposition and left invariance of
Haar measure identify it with the sum of the projected measures of the
unions, one per level. Here `planeThetaMeasure_eq_sum` evaluates the
product with counting measure directly, using sigma compactness of the
ambient group to obtain s-finiteness. No finite covolume assumption is
needed.

Given product integration at every level with a stabilizer Haar measure
and an s-finite vector measure, `planeThetaMeasure_unfold` applies
`planeProjection_map_restrict` to those unions. Each resulting summand
is the vector measure scaled by the corresponding stabilizer domain mass
in the extended nonnegative reals.
