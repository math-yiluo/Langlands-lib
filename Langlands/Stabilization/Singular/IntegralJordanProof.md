# Integral topological Jordan decomposition under geometric conjugation

`integralJordan` proves `Langlands.Stabilization.Singular.IntegralJordanStatement`.
This is a step in the finite-order approach to integral conjugacy in Kottwitz,
*Stable trace formula: elliptic singular terms*, Proposition 7.1, pp. 385–387.
The argument also works for an affine finite-type integral model without a
smoothness hypothesis.

Let $p$ be the residue characteristic. The locus of elements whose iterated
$p$-powers converge to the identity is open by `ToralDensity.isOpen_topUnipotent`.
The congruence neighborhood basis supplies an open subgroup contained in this
locus, and the integral subgroup is compact. The closure of the cyclic group
of $g$ is therefore compact. The ambient group argument in `TwistedJordanProof`
produces commuting factors $g=su$ where $s$ has finite order prime to $p$ and
$u^{p^n}\to 1$. Since $s$ is a limit of powers of $g$, both factors lie in
the integral subgroup (`IsTopologicalJordanDecomposition.mem_subgroup_iff`).

The coefficient embedding of the field in its separable closure is isometric
for the chosen norms, so extension of rational points is continuous. The same
decomposition thus holds after scalar extension by `map_topologicalJordan`.
The image of the rational integral subgroup in the geometric points is compact
and closed. Applying the subgroup test to the conjugate decomposition gives
the equivalence of integrality for the conjugate of $g$ and simultaneous
integrality for the conjugates of $s$ and $u$.
