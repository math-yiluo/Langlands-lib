# Simultaneous interpolation with the deck action

Let $q$ be a linear map from pairs of chart functions of a diagonal
pencil to a finite vector space $S$ over its finite base field $k$.
The condition `Supported q N M` says $q$ vanishes whenever the two
components are multiples of the respective parameter powers $t_1^N$
and $t_2^M$. Let the deck group $C$ act linearly on $S$, with $q$
equivariant. Fix a system of homogeneous toral generators on which the
specified action of $C$ on a root datum acts linearly. Suppose $|C|$ is
invertible in $k$.

For every sufficiently large $m$, every tuple in $S$ satisfying the
generator matrix relations, with entries in the image of $q$, lifts to
a tuple satisfying the same relations under the deck action. Each
entry of degree $d_i$ lifts to a section of degree $m d_i$. The bound
on $m$ is independent of the tuple.

To see this, first take a preimage of an individual value in the range
of $q$. Two-fibre interpolation in `DiagonalSections` matches this
preimage modulo the two parameter powers, so gives the same value of
$q$. Finiteness of $S$ makes the bound uniform. Since $d_i>0$, the same
bound works with $m$ replaced by $m d_i$. The graph `jetGraph` of $q$
on sections in each degree is a deck-stable linear constraint. Applying
`Compatible.interpolate` from `InvariantInterpolation` to these graphs
makes the lifts equivariant while keeping their images fixed.
