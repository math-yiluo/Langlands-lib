# Bounding the degrees of homogeneous toral generators

Suppose the character lattice is free of finite rank, the Weyl group $W$ is finite, and $T$ is a homogeneous polynomial generator system for the toral invariants over a field $k$. Then `degree_le_card` gives

$$
\deg T_i\le |W|
$$

for each generator. This supplies a uniform bound when both the coefficient field and the choice of homogeneous coordinates may vary.

For a lattice linear form $z$, consider its Weyl orbit polynomial

$$
P_z(t)=\prod_{w\in W}(t-wz).
$$

The coefficients are invariant by `coeff_orbitPolynomial_mem` in `Ngo.DeltaCodimension.RootStratumProof`. `orbitCoefficient` expresses each coefficient in the coordinates of $T$. By induction on the set of factors, the coefficient of $t^j$ in a product of $s$ such factors is homogeneous of degree $s-j$ for $j\le s$ and zero above that range. Indeed, adjoining a factor shifts one coefficient and subtracts another multiplied by a linear form. Hence `weighted_iff` gives weighted degree $|W|-j$ in generator coordinates for $j\le |W|$.

Suppose $\deg T_i>|W|$. Evaluate the generator algebra at $X_i=1$ and $X_j=0$ for $j\ne i$. The toral algebra is finite over the invariants by `toralAlgebra_finite`, so there is a maximal ideal $Q$ of the toral algebra lying over the kernel of this evaluation. All generators of degree at most $|W|$ belong to $Q$.

Any weighted homogeneous polynomial of positive degree $d$ vanishes under a homomorphism killing all variables of weight at most $d$. Indeed, each contributing monomial contains a variable and every such variable has weight at most $d$. This kills all nonleading coefficients of $P_z$ modulo $Q$. Since $P_z$ is monic and vanishes at $z$, we get $z^{|W|}\in Q$, hence $z\in Q$ by primality. This holds in particular for the linear forms of a lattice basis. The same vanishing argument in basis coordinates now puts the positive-degree generator $T_i$ in $Q$, contradicting its value $1$.
