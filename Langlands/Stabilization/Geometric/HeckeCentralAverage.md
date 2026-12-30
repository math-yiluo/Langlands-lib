# Central averaging of compact weights

For the fixed-character tests used in Arthur, *A stable trace formula III.
Proof of the main theorems*, §3, pp. 39–41, (3.10)–(3.12′), consider the
passage from ordinary smooth compact weights to smooth functions compact
modulo the central torus. Write $H_j$ for the component of the height
domain and $\iota_j$ for the inclusion of $W_V$ in $H_j$. The map `incl`
is a closed embedding by the corresponding fact in the full product.

For a measure $\nu$ on $W_V$, `CentralAverage.average` defines

$$
A_\nu f(j,x) = \int_{W_V} \zeta_V(z) f(j,\iota_j(z)x)\,d\nu(z).
$$

* `continuous_local` uses the isomorphism identifying the chosen local
  torus, scalar extension on points, the equivalence of completion models
  and the continuous adelic character. Taking the finite product gives
  `continuous_character`.
* For a left invariant measure, `equivariant` changes variables by left
  translation and uses commutativity of $W_V$ to obtain the multiplier
  $\zeta_V(z)^{-1}$ for a central translate of the argument.
* For compactly supported $f$, `support` bounds the topological support
  modulo the centre using $\operatorname{tsupport}(f)$ itself. On each
  component the product of the closed image of $W_V$ and the compact
  part of this support is closed and contains every nonzero value's
  argument.
* Suppose further that $f$ satisfies `SmoothOnDomain` and $\nu$ is finite
  on compact sets. `smooth` chooses a compact neighbourhood $A$ of a
  point of $H_j$. If $C$ is the part of the topological support in $H_j$,
  then the integrand vanishes outside $\iota_j^{-1}(CA^{-1})$ for every
  argument in $A$. This common bound is compact. Pull the measure back
  to the compact subtype and apply `ArchAverage.smooth_average` there
  with the right translator equal to one.

These conclusions apply to Haar measure. Finite type under the maximal
compact is a separate condition.
