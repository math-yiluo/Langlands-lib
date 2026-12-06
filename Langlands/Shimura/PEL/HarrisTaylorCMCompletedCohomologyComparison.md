# Canonical scalar extension of Harris cohomology

Fix a small level of the Harris CM Weil tower with supplied representability
data and complex uniformization. The constructions also use relative dual
scheme existence and geometry and geometric coarse rigidity at the chosen
level. Let the coefficients come from a finite-dimensional algebraic
representation over a number field \(K\), let \(p\) be a finite place of
\(\mathbb Q\), and let \(\lambda\) be a place of \(K\) above \(p\).

In every degree the canonical maps into cohomology of the completed Betti
sheaf become isomorphisms after scalar extension to \(K_\lambda\). The
integral source is the cohomology of the inverse limit of the topological
torsion coefficient sheaves, extended along `harrisCoefficientComponentMap`
from `HarrisCoefficientIntegers K p` to \(K_\lambda\). The rational source is
the cohomology of the replicated rational Betti sheaf, extended along
\(K \to K_\lambda\).

The proof uses the vertex-star cover of a finite triangulation of the
complex level. A nonempty intersection is contractible and lies in one
copy of the quotient. On each intersection the integral torsion stages
are constant, and their limit is constant. The rational and completed
sheaves are constant by Betti evaluation on the quotient copy. This
gives acyclicity for the Čech term functors, including for the completed
sheaf after restriction of scalars.

On each tuple intersection, the canonical section maps into the completed
sheaf identify with the corresponding maps in the Betti frames on the
copies. Their scalar adjuncts are isomorphisms from the evaluation
isomorphisms on the nonempty copies and the zero section modules on the
empty copies. Finite product coordinates combine these into the section
isomorphisms used in the finite-cover criterion. Flatness of the two scalar
maps gives the exact scalar extension required by that criterion.
