# Local inertia groups on the marked component

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.4.2 (p. 95),
describes the inertia group by fixed points on the component containing
the chosen mark. Proposition 4.10.3 (pp. 72–73) uses local component
conditions at the points of the curve outside the regular locus.
`SplitComponentInertiaStatement` connects these two ways of indexing
inertia conditions. It concerns the subgroups alone.

Let the base curve be smooth of relative dimension one, proper and
geometrically connected over a scheme. Suppose the cameral map is finite
and étale over the designated regular open, and the auxiliary cover is
finite étale. Require an invariant cameral map, simple transitivity over
the regular open, and splitting deck sections. Take a parameter over an
algebraically closed field, with a mark lying over the regular open, and
a `SplitComponent` realizing the pair of subgroups in $W\rtimes D$.
Write $I$ for the first subgroup and $M$ for the second. Denote the
projection of the marked normalized component by $p$ and the regular
open of the geometric curve by $U$.

* `exceptional` is the inverse image of the complement of $U$ under $p$.
* `stabilizerAt` is the subgroup $M_y$ of $M$ fixing the underlying
  point $y$ of the marked component.
* `weylInertiaAt` is the inverse image of $M_y$ under the inclusion
  $W\to W\rtimes D$, using the inclusion of $M$ in the same group.

The statement says that the exceptional set is finite, consists of closed
points and maps onto the complement of $U$. At each such point the Weyl
subgroup maps onto $M_y$ in the semidirect product. The images of these
Weyl subgroups generate $I$, with all points above each exceptional
base point included. An empty exceptional set gives trivial inertia.

The rationale is that the marked component is a curve finite and
surjective over the geometric curve. The mark ensures that the inverse
image of $U$ is nonempty. Its complement therefore consists of finitely
many closed points. Over the algebraically closed field each of these
points determines a unique rational point, so its stabilizer fixes a
geometric point. Projection to the auxiliary cover forces the outer
coordinate of such an element to be trivial. Over $U$ simple transitivity
rules out any nonidentity stabilizer of a geometric point. These facts
reduce the generators in §5.4.2 to the indicated local groups.
