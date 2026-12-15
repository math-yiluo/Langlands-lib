# Growth of ordinary principal fixed spaces

Let $F$ be a nonarchimedean local field of characteristic zero with residue cardinality $q$, let $d=r+1$, and let $K_j$ denote the principal subgroup in $\mathrm{GL}_d(F)$ at level $j$. For any irreducible admissible complex representation $\rho$ on a space in `Type`, `kpLinearPrincipalBound` proves `KPLinearPrincipalBoundStatement`. There is a nonnegative real $C$ such that

$$
\dim \rho^{K_{2m}} \leq C q^{md(d-1)} \qquad(m>0).
$$

The estimate follows from the Library's ordinary character bounds and the exact integral scaling in `KPPrincipalWeyl`. By `BaseChange.characterLocalIntegrability` the character is represented by a locally integrable density locally constant at regular semisimple elements. `BaseChange.compactCharacterDiscriminantBound` gives a uniform bound on the product of its norm with the Weyl factor $\Delta$ on the regular part of $K_0$. All the principal subgroups lie in $K_0$.

The lemma `PrincipalLayer.principal_integral_bound` integrates this inequality using conullity of the regular locus, positivity of the Weyl factor there, and `PrincipalLayer.principalWeyl`. It also applies to densities varying with the level if the product bound is uniform. `PrincipalLayer.integral_trace_density` evaluates the norm of the integral of a trace density over a compact open subgroup by `Character.distribution_subgroupIndicator`. The result is the volume times the dimension of fixed vectors. Cancelling the positive volume gives the claimed inequality.
