# Isotropy for directions in a common Borel frame

`Langlands.Ngo.Local.DiscFlagIsotropyStatement` uses a split pinned group
over a field $k$ and finite Lie coordinates. A symmetric matrix $S$ over
$k$ is preserved by the adjoint action over every commutative $k$-algebra,
and each adjoint differential is skew with respect to it. These are the
pairing hypotheses available in `DiscFlagDirectionsStatement`.

Take maps $i:A\to E$ and $r:A\to L$ of commutative $k$-algebras. The
intended maps are passage from a valuation ring to its field and residue
field. Write $\mathfrak b$ and $\mathfrak u$ for the Lie algebras of the
positive Borel and its unipotent radical. Let $Y$ over $A$ reduce into
$\mathfrak b(L)$, put $Z=iY$, and fix $a\in G(E)$ carrying $Z$ into
$\mathfrak b(E)$ by the adjoint action. A direction $x$ over $E$ satisfies
two conditions.

* There is a correction $v$ over $A$ with $rv\in\mathfrak b(L)$ and
  $\operatorname{Ad}(a)(x-iv)\in\mathfrak b(E)$.
* The bracket $[Z,x]$ is the image of a vector over $A$ reducing into
  $\mathfrak u(L)$.

For two such directions $x,y$ the scalar $S(x,[Z,y])$ lies in
$i(\ker r)$. No injectivity or surjectivity of the maps is required.

This derived result is motivated by the local fixed flag dimension
problem of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.7,
pp. 46–47. After subtracting the corrections, the two directions pair
trivially in the common Borel frame because the Borel bracket lands in
$\mathfrak u$. Terms involving a correction vanish after reduction by
Borel orthogonality. This is the pairing calculation before clearing
denominators in the enlarged flag lattice.
