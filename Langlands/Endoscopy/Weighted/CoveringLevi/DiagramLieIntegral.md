# The integral torus character for a covering Levi

The [root comparison for a covering Levi](../DiagramLeviRoots.md) requires every symmetric root to lift.
The [full root cover](../DiagramLieIntegral.md) lifts every root.

For a matched diagram with its folding, `DiagramLeviRoots`, transfer roots and compatible Galois data, fix a pinned splitting of the covering centralizer and the ambient standard Levi and model data `LiePinnedLevi` and `LiePinnedIntegral`. `DiagramTorusMatch.leviTorusCharacter` is a homomorphism to the complex units on the intersection of the image of the rational ambient pinned torus with the integral points of the group. `leviTorusConjugation` gives the corresponding rational Lie automorphisms. Both use `fromPinned`, which leaves each rational point unchanged. The action is multiplicative by `conjugation_mul`.

For the rational Lie orbit factor $d$ of that splitting, `torus_transformation_of_levi` gives both

$$
 d(e_g Y)=\chi(g)d(Y),\qquad d(e_g^{-1}Y)=\chi(g)^{-1}d(Y).
$$

Here $e_g$ is `leviTorusConjugation` and $\chi$ is `leviTorusCharacter`. The two equations specialize `rationalFactor_conjugation_of_levi` to the ambient characters of the actual torus. `pin_weights` recovers the source action on characters from the pinned splitting and `equivariant` compares the model coordinates with Galois transport.

Suppose also that the first root test holds and the barred based action on inertia is nontrivial. Then `leviTorusCharacter_ne_one` proves $\chi\ne 1$. The ambient splitting over the inertia fixed field gives both the ambient and source unramified actions. The integral inertia detection theorem `ramified_character_of_levi` now applies, and surjectivity of `fromPinned` brings its witness to the rational torus. `exists_torus_multiplier_of_levi` chooses one such point for all $Y$.

In `torus_row_cancels_of_levi`, the rational base vector belongs to the pinned stable class, the weighted points represent the rational orbits in this class, and weighted terms including measures admit transport between conjugate orbits under the integral torus. Identifying the pinned class with the rational stable orbit and applying `row_cancels` at the chosen point yields the cancellation criterion. At each index $r$ the factor uses the image of `W.point r` under the same map to the rational Lie algebra. This is the ramified Lie factor argument of Waldspurger §5.4 with the geometric input and the integral transport hypotheses explicit.
