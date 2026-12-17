# Comparing weighted class sums on a covering

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.7 p. 157,
refers to the comparison for the preceding descent formula. The rearrangement
of integrals used here comes from §4.4 pp. 144–146. `ClassSumStatement` is
the analytic comparison with the geometric inputs made explicit.

Use the group actions, normal covering image, generating condition, equivariant
injection $f$, two invariant subsets $X=f(Y)$, systems of representatives,
stabilizer condition and assignment $(p,a)$ of `ClassPartitionStatement`.
The index sets of rational classes are now finite. The groups are second
countable locally compact Hausdorff groups, the homomorphism $j$ is continuous
and the measures use Borel structures. For each covering class above each
ambient class `MatchedHaar` specifies closed stabilizers, Haar measures
(right invariant also on the stabilizers), compatible quotient measures and
the small subgroup and Haar data of `LocalProduct`.

Take a common finite index set of vertices, finite-dimensional real normed
spaces with additive Haar measures $\mu,\mu'$, and a real linear isomorphism
$e$ pushing $\mu'$ to $\mu$. On the chart for $r$ assume the family of ambient
vertices at $a_rj(h)$ equals the image under $e$ of the covering vertices at
$h$ up to one translation independent of the vertex index. Assume further
$f^{-1}(U)=U'$ for the two unit tests and integrability of each weighted
ambient orbital integrand. Write $J_i,J'_r$ for the integrals of the orbit
tests weighted by the volume of the convex hull of the vertices, using
`arthurIntegral`. For any complex coefficients $c_i$ one then has
$$
  \sum_i c_i J_i = \sum_r c_{p(r)} J'_r.
$$
The inputs involve the Haar measures on the groups, the lattices and the
families of vertices. Agreement of the quotient measures on the charts and
agreement of the Arthur weights are consequences. Identifying the two Lie
discriminants for a particular choice of $c_i$ is a separate algebraic step.
