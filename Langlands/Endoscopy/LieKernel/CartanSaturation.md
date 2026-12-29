# Volume of a saturated open set of Cartan parameters

Let $F$ be a nonarchimedean local field of characteristic zero and $L$ a
finite-dimensional Lie algebra over $F$ with solvable radical equal to its
centre. Use the module topology and the Borel measurable space. Write
$A$ for the group of $F$-linear Lie automorphisms fixing the centre
pointwise. Give $L$ and an abelian linear subspace $T$ arbitrary additive
Haar measures $\mu$ and $\nu$, respectively.

`CartanSaturationStatement` asks for the following volume estimate. For
each compact $K\subseteq L$ there is a finite $C\ge 0$ such that
\[
  \mu\bigl(K\cap\{e(y)\mid e\in A,\ y\in B\}\bigr)
      \le C\delta\,\nu(B)
\]
for every relatively open $B\subseteq T$ and every $\delta>0$ such that
for all $y\in B$,
\[
  \ker(\operatorname{ad} y)=T,\qquad
  |\det(\operatorname{ad} y\mid L/T)|_F^{1/2}=\delta.
\]
The second expression is `Weighted.lieDiscriminantFactor` with the
residue-normalized absolute value. The inequality uses the outer measure
of the intersection and allows unbounded $B$. In particular, $C$ must be
uniform as $\delta$ tends to zero.

This is an internal geometric estimate motivated by the measure identity
`WeylConcrete.map_orbit_cartan` for rational adjoint orbits. The Jacobian
on the parameter set $B$ contributes $\delta^2$, while the normalized
orbital integral uses one factor $\delta$. An upper bound of order
$\delta\nu(B)$ on the ambient volume therefore gives just the required
cancellation. Using all centre-fixing automorphisms makes the estimate
intrinsic to a Lie algebra. For example, when $L$ is abelian they act
trivially and a nonempty $B$ requires $T=L$ and $\delta=1$.

This module states the estimate. It does not prove it.
