# Infinitesimal characters in transfer rows

`Langlands.Endoscopy.Archimedean.PW.Levi.SpectralRowsStatement` formalizes the finite expansion used in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4, pp. 461–463. The source is `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`. The input from the character identity is motivated by IV.3.3, pp. 460–461, and the simultaneous formulation by IV.3.5, p. 464.

## Orbits and characters

`Orbits G U` is the quotient of the parameter space $U$ by the group $G$. Here $G$ denotes the ambient Weyl group $W^\theta$, and $H$ the auxiliary Weyl group. `ParameterMap` specifies the inclusion of groups and an equivariant identification of $V$ with $U$. This models the identification of the auxiliary parameter space with $\widetilde\mu(\omega)+\mathfrak h^{\theta,*}$ on p. 462, using only its equivariance. `ParameterMap.orbit` sends an $H$-orbit to the $G$-orbit it generates. The first conclusion is finiteness of every fibre for finite $G$.

For each Levi, `Characters` carries `PW.Blocks` and an orthogonal basis in those blocks. Its local types represent infinitesimal characters at that Levi. `ambient` sends them to the corresponding spectral types of the ambient group. The family `act` represents central operators on elliptic distributions. Each operator acts by the specified scalar on each block. The only separation hypothesis needed is that equality of all those scalars implies equality of ambient types. No multiplication law on the indexing set `Center` is required.

## Character evaluations

For a linear map $\Phi$ into the product of the Levi Paley–Wiener spaces, `traceAt` evaluates the family $\Phi(f)$ at a distribution and a parameter by linear extension in the distribution. `eigenSpan C Φ x` is the span of these functions of $f$ for joint eigendistributions of ambient type $x$. The second conclusion identifies this span with the finite linear combinations of the scalar evaluations labelled $x$. This holds for arbitrary $\Phi$, allowing relations between the evaluations.

For a Weyl operator, the third conclusion gives `PreservesTypes` under the hypothesis that every transformed evaluation belongs to the corresponding span on the product. The fourth conclusion applies to a test transfer $T_d$ with stable transform $\Psi$ and auxiliary labels $\nu$. It assumes that for every $y$ the function

$$
 f\longmapsto \Psi(T_d f)(y)
$$

belongs to the span at $q(\nu(y))$, where $q$ is `ParameterMap.orbit`. It supplies `CompactTransfer.Rows` with that specific orbit map. A character identity expressing the function as evaluation against a transferred elliptic distribution with the prescribed joint eigenvalues gives the span hypothesis. Sums over components also suffice, and the zero functional for an irrelevant Levi belongs to the span. The result extracts the finite rows from these hypotheses. It assumes the character identities and infinitesimal character comparison in this form.
