# Compact intertwiners into the Zuckerman module

Let $E$ be a finite-dimensional compact pair module in the universe used to
form representative functions. Let $V$ carry the full Lie algebra action
$\rho$. For any complex Lie subalgebra $t$ of $\mathfrak k$,
`compactIntertwinerEquiv` identifies

$$H^q(\mathfrak k,t;\operatorname{Hom}_{\mathbb C}(E,V))
  \simeq \operatorname{Hom}_K(E,\mathrm{space}(\rho,t,q)).$$

Here the action on the right is right translation on the cohomology used in
`pairModule`. On the left `homAction` uses `BGChase.homLie` with the action
on $E$ and the restriction of $\rho$. Thus $X$ acts on $p$ by
$\rho(X)p-p\,dE(X)$.

This is the matrix coefficient specialization of `MultiplicityData.equiv`.
The realization `coefficientData` sends a linear map $p$ to the intertwiner
$e\mapsto(k\mapsto p(k e))$. Evaluation at the identity recovers $p$, and
right equivariance shows that every intertwiner has this form. The formula
for `leftLie_coeff` identifies the diagonal Lie action with `homAction`.
Applying the general comparison now gives the equivalence. On a cocycle $z$,
the class corresponds to the map sending $e$ to the class represented by
$x\mapsto(k\mapsto z(x)(k e))$, with $x$ a tuple of Lie algebra arguments.
