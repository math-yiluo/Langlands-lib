# Finiteness and convergence for regular elliptic orbital integrals

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §8.1 and Proposition 8.2, pp. 390–391, counts the adelic conjugacy classes meeting a compact set that come from rational semisimple elements of the quasi-split group. The application on p. 392 also uses Corollary 7.3 on p. 387 to ensure convergence. `RegularOrbitFinitenessStatement` gives a formulation for strongly regular elliptic elements, including the comparison of the two descriptions of the adelic locus and a compactness assertion sufficient for convergence.

`InnerIdentification J G` uses a geometric isomorphism $\psi:J\to G$ for which $\sigma(\psi)\psi^{-1}$ is inner for every $\sigma\in\Gamma_F$. The reference group $J$ can be the quasi-split group or $G$ itself. A `StrongClass` in $J$ has a chosen rational representative $\gamma_0$ with elliptic torus centralizer. `image` is the geometric conjugacy class of $\psi(\gamma_0)$.

* `LocallyFrom` asks for geometric conjugacy of the component $x_v$ to $\psi(\gamma_0)$ at every place, tested in common algebraically closed overfields of $F_v$ and $\bar F$ over $F$. The connected centralizer makes this the local stable condition. The statement identifies it with membership in `adelicLocus`, which tests conjugacy over $\mathbb A_F\otimes_F\bar F$.
* For compact $C\subset G(\mathbb A_F)$ the set of pairs of a reference stable class and an adelic conjugacy class above it meeting $C$ is finite. This records the reference class in the count. Allowing a reference inner form amounts to restricting to the geometric classes with representatives there.
* For each point $y$ of the adelic locus, the inverse image of $C$ under

  $$G_y(\mathbb A_F)\backslash G(\mathbb A_F)\longrightarrow G(\mathbb A_F),
  \qquad g\longmapsto g^{-1}yg$$

  is compact. Here the subgroup denotes the centralizer in the adelic group. This formulation of the analytic step uses the compactness of the integral orbit preimage at good places implicit in the argument for Corollary 7.3, and closed semisimple orbits at the remaining places.
* For any compatible quotient measures the descended orbital integrand of every continuous compactly supported complex function is integrable. The ordinary orbital map uses `twistedOrbitFunction` with the identity endomorphism.
