# Compatible lifts of rigid lattice classes

This gives a refinement argument for the lattice in Kaletha, *Rigid inner
forms of real and p-adic groups*, Ann. of Math. **184** (2016), §4.1 and
Theorem 4.11. It uses the fibre product of z-extensions from
[ZExtensionMorphismDominationProof](../../../GroupScheme/ZExtensionMorphismDominationProof.md).

Let $X,Y$ be valid reductive objects and let $f:G_X\to G_Y$ and
$b:\bar G_X\to\bar G_Y$ commute with their quotient maps. Take
z-extensions $z:A\to\bar G_X$ and $t:B\to\bar G_Y$. Write $P_z$ and $P_t$
for the corresponding pullbacks to $G_X$ and $G_Y$.
Whenever $s:A\to B$ lies over $b$, `ReductiveObject.pullHom` sends a
pair in $P_z$ to the pair given by $f$ and $s$ in $P_t$. The two projection
identities characterize this map and show that it respects the central
subgroups if $f$ does.

Suppose classes on $P_z$ and $P_t$ in the respective rigid torsion lattices
have compatible projections under the map induced by $b$ on the augmentation
quotients. `ReductiveObject.exists_pull_refinement` gives a z-extension over
$\bar G_X$ mapping to both extensions, together with a class on its pullback
and a representative projecting to representatives of the prescribed classes.

* Choose a representative on $A$. Its image in $\pi_1(\bar G_Y)$ agrees with
  the image from $B$ modulo augmentation. `exists_pull_representative` makes
  these images equal by subtracting a lift of the difference. The lift lies
  in the augmentation submodule by `augmentation_map_eq` and the surjection
  $\pi_1(P_t)\to\pi_1(G_Y)$ in [PullLattice](PullLattice.md).
* `ReductiveLattice.refinement` takes the fibre product $A\times_{\bar G_Y}B$.
  Projection to $A$ is a central quotient by the kernel torus of $t$. The two
  exact sequences of fundamental groups therefore have the same kernel,
  with the identity on it. `refinement_fundamental` first lifts the element
  of $\pi_1(A)$ and then corrects its second projection by a kernel element.
  The projections jointly detect zero by injectivity on this kernel.
* Both original representatives have zero norm at some splitting levels by
  [NormLattice](NormLattice.md). Pass to a common refinement also splitting
  the fundamental group of the fibre product. Equivariance sends the norm of
  the lift to zero in both factors, so it vanishes. The first projection
  identity gives the required class over $X$.
