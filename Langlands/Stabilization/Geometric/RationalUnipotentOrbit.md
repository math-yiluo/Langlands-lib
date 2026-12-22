# Rational representatives of unipotent orbital labels

`Langlands.Stabilization.Geometric.RationalUnipotentOrbitStatement` concerns
a `Descent.RationalOrbit` at a finite set $S$ of places of a number field.
This supplies a component of the global K-group, a rational element $x$
and its semisimple part $s$, the corresponding local Jordan decompositions,
boundedness of both elements away from $S$, and the character condition
on the semisimple stabilizer. The set $S$ contains all archimedean places.
Fix a distribution basis and levels $K_v$ hyperspecial outside $S$.

Let $E$ denote the embedding of the common central torus in this component.
Write $Z_{S,o}$ for `Descent.centralUnits`, the rational $z$ with
$E(z)_v\in K_v$ at every $v\notin S$.

* The orbital label of $x$ lies in `D.Γunip` if and only if there exists
  a unique $z\in Z_{S,o}$ for which $u=E(z)^{-1}x$ is unipotent.
* For such a label the stabilizer of the rational conjugacy class of $x$
  under translation by **all** rational torus points is trivial.
* Whenever a rational $z$ makes $u$ unipotent, $E(z)=s$ and
  $z\in Z_{S,o}$. Each adelic conjugator takes $x$ into the prescribed
  levels outside $S$ if and only if it does so for $u$. The tuple $u_S$
  belongs to the height domain and is unipotent. The unipotent tuples in
  the same component belonging to the orbital class are exactly its
  conjugates by elements of that domain.

## Origin and scope

This is a derived application of the semisimple class convention in Arthur,
*A stable trace formula I. General expansions*, §1 pp. 17–19, to the
central units, stabilizers and outside condition in §2 pp. 28–30,
especially (2.6) (`arthur-stable-trace-formula-I`). The semisimple factor
in the identity fibre comes from the rational torus. Its boundedness
puts it in the outside levels by centrality and maximal compactness.
The result concerns the representatives and the tests on them. It does
not compute the measure ratio in (1.4) or the coefficient in (2.6).
