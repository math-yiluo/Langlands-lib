# Specialization of the marked inertia and monodromy pair

`Langlands.AlgebraicGeometry.StratifiedMonodromyStatement` formulates
the family argument of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Proposition 5.4.3 through §5.4.6 (published edition, pp. 95–97).
In the cameral setting the cover includes the pullback to the splitting
torsor of the curve, as in §5.4.2.

## Family and assertion

Over an algebraically closed field, let \(X\) be a smooth projective
geometrically connected curve, \(A\) a scheme of finite type, and
\(Y\to A\times X\) finite flat and surjective. `MarkedCoverFamily`
specifies a finite group action in the statement, a regular open on
which the cover is étale with simply transitive action on geometric
fibres, and a section over \(A\) above a fixed rational point of \(X\)
lying in that open. The open thus meets every curve fibre. Each element
fixing a geometric point must be killed by a positive integer invertible
in the field.

Suppose \(p:N\to A\) is of finite type with a finite frontier
stratification of \(A\) over whose pieces it is finite, radicial
and surjective. An equivariant simultaneous normalization over \(N\)
is given. `IsLift` asks for a section of that normalization over \(N\)
which maps to the prescribed mark.

The statement asserts existence and uniqueness of the lift. For this
lift, the inertia and component stabilizer on every geometric fibre
over \(N\) agree with a single pair for the corresponding stratum of
\(A\). The function from strata to pairs is monotone for inclusion
in both coordinates, with the special stratum below the general one.
The lower loci for pairs are closed and the exact loci are locally
closed as subsets of \(A\).

## Reduction by finite étale covers

The normalization is expected to be an isomorphism over the smooth
locus of the family, giving the lift. The inverse image of a stratum
is connected by the finite radicial description. The connected-family
argument for the marked component and its fixed points gives constancy
there.

For specialization, one can use the following reduction to components.
For each pointed finite étale cover \(E\to X\), test whether the mark
and its translate with the same \(E\)-coordinate belong to the same
component. The test on the normalization can be computed over the
regular open because the complement misses every generic point of the
normalized fibre, also after étale pullback. On the regular open the
family is smooth, so the component selected by a section is open. The
test thus holds on an open subset of \(A\). It is constant on each
stratum by using the smooth proper normalizations pulled back to \(E\).
Consequently membership for the special stratum implies membership
for the general stratum by the frontier condition.

Taking \(E=X\) gives the stabilizer inclusion. For inertia, choose
a rational point of the general stratum and a pointed finite étale
cover realizing inertia there, as in the kernel description of
§5.4.2. This choice is possible at a single point since the field is
algebraically closed and the stratum is nonempty of finite type.
Inertia on the special stratum passes every such test. These two
inclusions yield monotonicity, from which the topological conclusions
follow using the frontier condition.
