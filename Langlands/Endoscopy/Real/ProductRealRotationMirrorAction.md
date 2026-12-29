# Reflection in the distinguished rotation plane

Fix a real chart $e$ of a marked orthogonal space, with complex chart $E$. The distinguished index is `none` before the chamber ordering. The involution exchanging the two complex weight lines at this index has a real representative $r$. Indeed, `realEllipticTwistedInvariant` at the identity of the compact torus supplies `realMirror` with complexification `E.mirror`. The square of the exchange is the identity, so uniqueness of real restriction gives $r^2=1$. The same argument applied to `mirror_rotate` gives

$$
r\,e(u)=e(\theta u)\,r,
$$

where $e(u)$ denotes the chart rotation and $\theta$ inverts the distinguished circle. Thus `mirrorComponent` sends $-1$ to $r$ and splits the determinant in the sense of `det_mirrorComponent`, with signs cast to real numbers.

For connected real points and compact Cartan, the norm-one slice is the whole group. A rotation model $M$ therefore identifies $G$ with the special orthogonal group via `groupIso`. Pulling conjugation by `mirrorComponent` through this identification defines `mirrorAction`.

Assume the frame forms are linearly independent. The signed move `mirrorMove` inverts the coordinate indexed by `chamberOrder hn none` and leaves the permutation trivial. It preserves every plane sign. Surjectivity of the torus coordinates supplies a Cartan element with the transformed coordinates. The displayed conjugation formula and the compatibility of $M$ on the Cartan show that this element is the image under the action of $-1$. This proves `mirrorAction_preserves` without requiring the reflection to lie in the special orthogonal group.

If $M$ and its inverse are continuous, then so is the action by each sign, by continuity of conjugation. `mirrorAction_marked` now follows by `MarkingAction.of_continuous`, which supplies smoothness and preservation of regularity. The construction uses a given rotation model and does not assert its existence.
