# A norm parameter system for geometric transfer

This module constructs the data of `ArchIntegrals.Parameters` and
`Parameters.ClassFiber` for the geometric norm correspondence. The
motivation is localization over prescribed semisimple supports in
Mœglin–Waldspurger, vol. 1, I.5.2 and I.5.7, with the geometric torus
correspondence of I.1.8. The equivalence relation on the target here is
conjugacy over the algebraic closure. These results do not classify the
finer real stable classes defined using (st1).

Work over an `RCLike` field with affine groups locally of finite type,
real Lie group charts on the source and auxiliary rational points, a norm
datum `N` and an auxiliary datum `E`. The norm datum includes Weyl
compatibility and descent of the nonzero twist determinant. Assume the
source and target are connected reductive with twists of finite geometric
outer order. For each rational semisimple source point we require
`OrbitRepresentatives` for its geometric class. This includes finitely
many rational conjugacy representatives and finite lists covering the
unipotents up to conjugation in the corresponding twisted centralizers.

`parameters` takes finite twisted trace coordinates on both groups, an
embedding of the algebraic closure into the complex numbers continuous
on the base, and a closed matrix representation of the geometric target.
The source uses the complex traces. The target adds characteristic data
relative to the geometric origin, as in `ArchNormMap`. `ArchNormSmooth`
provides continuity and smoothness after pullback by the auxiliary
projection, and geometric invariance gives all the required invariance
identities. The continuous extended norm agrees with the source traces
on the matching locus by `norm_related`. `Coordinates.finite_src` uses
the representative hypothesis to prove finiteness of rational orbits in
each source fiber.

For each geometric point $p$ with closed twisted orbit, `classFiber`
chooses the source trace value at $p$. `complex_mem_source` and
`norm_target` identify the semisimple source and target sets with the
prescribed parameter conditions. Every realized semisimple target value
in that norm fiber thus belongs to the finite image of `target N p`.
Equality of target values implies geometric conjugacy on semisimple points
by projecting to the twisted traces. The converse follows from invariance.
Both parameters are constant on points with a given semisimple part.
These assertions allow a class with no rational source representative.

`exists_parameters` chooses the trace coordinates, embedding and matrix
representation internally, using the linear embedding theorem for affine
groups over a field. The resulting system works simultaneously for all
such $p$. Construction of this system does not assert existence of
matching test functions or density of the matching rows.
