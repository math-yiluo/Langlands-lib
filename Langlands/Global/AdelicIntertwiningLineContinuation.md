# Meromorphic continuation of adelic intertwining evaluations along a spectral line

For a root presentation of a number-field parabolic \(P\),
`IsTransverseRegularParameterLine` is a condition on a direction \(v\)
in its complex character parameter space. Every root form for the
unipotent radical is nonzero at \(v\). For each regularity bound \(R\)
there is a right half-plane in \(z\) on which \(zv\) is \(R\)-regular.

`exists_meromorphic_intertwiningOperator_on_line` takes the parabolics,
Levi and radical morphisms, rational Weyl conjugation, Iwasawa compact
and automorphic function of `IntertwiningRootHyperplaneContinuationStatement`.
It assumes `IsTransverseRegularParameterLine` for the source parabolic.
It gives a threshold \(\sigma\) such that at every adelic point \(g\)
there is a meromorphic function on \(\mathbb C\) agreeing with the
evaluation of the intertwining operator at \((zv,g)\) whenever
\(\operatorname{Re}(z)>\sigma\).

## Proof

The root-hyperplane continuation theorem supplies a finite expansion
of the operator on a regular region and local clearing data for its
scalar evaluations. The empty expansion gives the zero function.
For a nonempty expansion the scalar coefficients provide a common
open dense domain in coordinates, and their finite sum with constant
coefficients remains meromorphic there.

The regular-region holomorphy theorem gives a bound for holomorphy of
the ordinary operator. On the regular region for the maximum of the
two bounds, the expansion equals the ordinary operator, so it is
holomorphic there as well. `union_of_differentiableOn` extends the
holomorphy domain to include this region. By continuity and density
the same clearing data hold on the enlarged domain.
The transverse line restriction yields a one-variable meromorphic
function. Eventual regularity puts the line in the enlarged domain
on a single right half-plane, giving the required agreement at every
\(g\).

## Origin

The meromorphic continuation and root-hyperplane pole statement are
Theorem 2.3 (3) and (6) of Bernstein and Lapid,
*On the meromorphic continuation of Eisenstein series*, J. Amer. Math.
Soc. 37 (2024), p. 191
(`bernstein-lapid-2024-meromorphic-continuation-eisenstein`).
The one-variable result combines their adelic continuation, the
holomorphy of the ordinary intertwining integral on its regular region
and restriction of the root-hyperplane clearing data to a transverse
line.
