# Common dual tori for semisimple centralizers

`DualTorusPlacementStatement` expresses the inclusions of fixed centres in the upper diagram of J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, pp. 160–161 (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). In particular the inclusions for a semisimple centralizer and its Levis can be expressed entirely on the common maximal torus.

`DualTorusPlacement D H` is a surjection from the character lattice of the ambient dual torus to that of the dual torus of $H$. Its `onTorus` is the corresponding embedding on complex points. Its `center` and `fixedCenter` are the images of the complex dual centre and its subgroup fixed by the specified pinned action. `DualPlacement.toTorusPlacement` retains these coordinates from a closed embedding of complex dual groups. No extension of a general torus placement to the whole group is required.

`TorusPlacedDual D Γ` includes a based datum, a torus placement and a pinned action. For such $A,B$, `A.CorootSubsystem B` gives an isomorphism $u:Y_B\to Y_A$ respecting the ambient coordinates. It sends each coroot of $B$ to a coroot of $A$. For every $\gamma\in\Gamma$ the difference between the two inverse actions on a character, compared using $u$, lies in the integral coroot lattice of $A$. The condition allows a change of action by the Weyl group of $A$.

The assertion is $Z(\widehat A)^\Gamma\subseteq Z(\widehat B)^\Gamma$ in the ambient coordinates. Indeed a central point is trivial on the coroot lattice. Thus it satisfies the subsystem equations and cannot distinguish the two actions on characters.
