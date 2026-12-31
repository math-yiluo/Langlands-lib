# Completing the inclusion to a central isogeny

`Cover` records a split torus $C$, a central isogeny from the product of the smaller group and $C$ to the larger group, its restriction to the product torus, and the prescribed pullback on the first torus. This construction is internal.

Write $p$ for restriction on characters and $r$ for the integral Weyl sum of projections to its kernel, with $r|_{\ker p}=d\,\mathrm{id}$ and $d\ne0$. In `complete_map` the map $(p,r)$ is injective by torsion-freeness. Its image contains every $d(x,k)$, since for $p(y)=x$ the element $dy+(k-r(y))$ has that image. The lemma allows any identification of the kernel with the second coordinate lattice.

`Model.cover` chooses the standard split torus with as many factors as the rank of the kernel. A basis identifies the kernel with its character lattice. The product character decomposition turns the completed map into a homomorphism of actual character lattices. It preserves roots bijectively since $r$ kills the roots and the product roots are exactly the first-factor pullbacks. The Weyl action intertwines because $r$ is invariant and the first-factor point lifts to a product normalizer acting trivially on the second coordinate. Applying `centralIsogenyOfWeights` and restricting the prescribed character map to the first factor gives the result.
