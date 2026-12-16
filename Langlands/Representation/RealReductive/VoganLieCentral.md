# Vanishing from a family of central operators

Let $j:Q\to L$ be an inclusion of finite dimensional complex Lie algebras,
$A\subseteq j(Q)$ a Lie subalgebra, and $\chi$ a linear form on $L$.
`KilledByCovariants` tests an element of $U(Q)$ against all linear functionals
$F$ satisfying $F(xy)=\chi(jx)F(y)$ whenever $jx\in A$. The test requires
that every such functional vanish on the element.

`centralSum` for a family $z_b$ in the center of $U(Q)$ takes a finitely
supported family $(v_b)$ in a $Q$-module to $\sum_b z_b v_b$.
`CentralSection` records a $Q$-linear right inverse. The index set may be
infinite. `acyclic_of_center` says that if a section exists on the restriction
of $V$ and each $z_b$ passes the test, then every `VoganLieResolution` of $V$
is acyclic after taking scalar $(A,\chi)$-covariants. For a single central
element acting as the identity, `acyclic_of_central_identity` uses a singleton
index set and the canonical section.

This internal criterion follows from `Comparison.acyclic`. Act diagonally on
the direct sum of copies of the restricted resolution. Surjectivity and lifting
through the differentials hold componentwise by `Finsupp.range_mapRange` and
`Finsupp.mapRange_surjective`. Centrality makes the sum map equivariant.
Naturality under the differentials and augmentation follows from
`intertwines_lift`, which extends the intertwining equations to $U(Q)$.
For any scalar covariant $f$ and vector $v$ in a free term, $y\mapsto f(yv)$
satisfies the test's covariance equation. Thus $f(z_b v)=0$ in each summand,
so $f$ kills the comparison map and the criterion applies.
