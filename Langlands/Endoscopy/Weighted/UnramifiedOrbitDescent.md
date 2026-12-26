# Descent of integral Lie orbits

Let $M$ be a model of $G$ over the valuation ring of a local field $F$.
Over the maximal unramified extension $L$, `RationalLie.unramifiedLattice`
is the Lie lattice of the base change of $M$, expressed in the rational Lie
space over $L$. Membership of a vector defined over $F$ is reflected by
extension, by `baseChangeMap_mem_lieLattice_baseChangeUnramified_iff`.
Integral points over $L$ preserve the lattice by adjoint equivariance.

These lemmas separate two descent arguments for the unit-discriminant
orbit calculation of Halleck-Dubé, Lemma 16.17(1), pp. 155–156.

* `exists_integral_of_defect` assumes the model reductive. Suppose
  $g\in G(L)$ takes a rational vector $x$ into the lattice, and
  $g\sigma(g)^{-1}$ is integral for every $\sigma\in\mathrm{Gal}(L/F)$.
  Integral coset descent for the smooth model with connected special
  fibre gives a rational point $a=g^{-1}h$ with $h$ integral. Its inverse
  carries $x$ into the original lattice by the two properties above.
* `descend_integral_transporter` starts with an integral $g$ carrying $x$
  to $y$ over $L$, both vectors defined over $F$. Assume the schematic
  centralizer $H$ of $x$ admits a smooth model over the integers of $L$
  with connected fibres and integral points given by inverse image from
  $M$. The latter condition gives Galois stability. The centralizer
  commutes with field extension, so the image of this subgroup is the
  intersection of the stabilizer of $x_L$ with the integral group.
  Each $g^{-1}\sigma(g)$ belongs to this intersection. The subgroup coset
  theorem `unramifiedSubgroupCoset` gives $a=gh$ defined over $F$ with
  $h$ in the intersection. Integrality descends, and injectivity of Lie
  scalar extension gives $a\cdot x=y$ over $F$.
