# Galois orbits and fields on the diagram torus

The explicit product of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, I.2.2, pp. 32–33, takes a factor for each Galois orbit
of indivisible restricted roots. `DiagramRootChart` constructs this index
and the individual fields from the following data of a diagram.

* `coord` identifies the character lattice of the quotient with the
  character lattice of the given group scheme $S$ after extension from
  $F$ to $K$. The intended application takes $K/F$ finite Galois and
  $S$ a torus split by $K$.
* `act` is the representation of $\operatorname{Aut}_F(K)$ on the
  cocharacters of the connected fixed torus. `dual` is compatibility of
  these coordinates with the map $\pi g$ from the fixed lattice to the
  quotient. Pairing $\sigma\chi$ with $\pi g(y)$ gives the pairing of
  $\chi$ with $\pi g(\sigma^{-1}y)$.
* `norms` and `period` give existence of the norm characters and the
  period relation of `DiagramRootOrbit` for all indivisible restrictions.

`point` evaluates characters at a rational point of $S$, using scalar
extension and the additive law on the character lattice. The relation
`rel` on original roots with indivisible restriction identifies two
roots when one restriction precomposed with a Galois transformation
equals the other. Identity, inverse and product of transformations give
the three equivalence laws. `Index` is the finite quotient and `orbit`
uses a representative and its norm character. `existsUnique_orbit`
proves that each original root with indivisible restriction is covered
by exactly one index.

`character` converts the chosen norm character to the lattice of $S_K$.
By `IsDiagramNorm.fixed_iff` and `dual`, its stabilizer consists of
exactly the automorphisms preserving the restricted root. Thus the
character field `rootField` has the fixed element description
`mem_rootField_iff`. In this field `value` gives the root norm of a
rational point. Its inclusion in $K$ is evaluation in the diagram
coordinates. The two sign tests in `DiagramRootOrbit.regular` therefore
supply regularity of every explicit term of the indicated kind from
`DiagramGroupRegular`. The construction uses a choice of representatives
and does not assert invariance under changes of auxiliary root data.
