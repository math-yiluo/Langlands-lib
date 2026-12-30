# Coroot displacement of a rational unipotent point

For a geometric chart $C$, let $T_g=\operatorname{Ad}(g)$ on the geometric
Lie algebra and write $H_a$ for the tangent of the coroot of $a$.
`Facet.Chart.CorootTest.vector` is the sum
\[
 B(g)=\tfrac12\sum_{a\in R}\pi_a(T_g H_a-H_a).
\]
This construction is used to test the full fixer. The factor $1/2$ makes
the resulting map in homogeneous coordinates have identity linear part.
Only arguments involving an actual root require two to be a unit.

## The geometric action

`spread` denotes the geometric span of a rational subspace. The toral
tangents belong to the span of the Lie algebra of the centralizer of the
apartment cocharacter $\nu$. Indeed `InApartment.mem_centralizer_iff`
places them in the image of the differential of the centralizer inclusion,
and `Lie.range_targetMapLinear_le_span` compares that image with the
rational one.

`project_root` and `project_toral` compute the absolute components of a
cocharacter weight projector. The calculation reduces by linearity to
rational weight vectors, where `InApartment.weight_support` gives the
answer. In particular the projector for weight $w(a)$ fixes $X_a$.
For a point of the dynamic unipotent subgroup the identity
$P_j T_g P_j=P_j$ from `FacetProjectionProof` then gives
$\pi_a T_g X_a=X_a$. The adjoint representation and the matrix nilpotence
lemmas in `UnipotentAdjointNilpotent` give nilpotence of $T_g-1$ over the
separable closure.

## Descent and the fixer

For a chart realizing the transport, `fixed_vector` shows that $B(g)$
is Galois invariant for every rational $g$. The coefficient action fixes
$g$, permutes the coroot tangents, and carries each projected vector to
the corresponding projected conjugate. `Denominator.rootCoord_smul`
accounts for the scalar relating the chosen root vectors. Reindexing
the sum by the transport permutation finishes the proof.

Suppose $g$ lies in the dynamic unipotent subgroup, has zero valuation
height and $T_gH-H$ has positive cocharacter support for every toral $H$.
Then `bound_vector_iff` identifies `C.Fixes v g` with the depth-zero split
bound on $B(g)$. Indeed `criterion` reduces preservation and reflection
of all split bounds to the individual coroot tests. These are precisely
the bounds on the root projections of $B(g)$ after cancellation of the
unit $1/2$, and the toral projection is zero.
