# The integral torus action on a pinned covering Levi

The [root comparison for a covering Levi](../DiagramLeviRoots.md) requires every symmetric root to lift.
The [full root cover](../DiagramLieCoverIntegral.md) lifts every root.

Let `V : LiePinnedCoverLevi M N` be the [pinned torus data](../LiePinnedCoverLevi.md) and let `I` be the [integral model data](../LiePinnedIntegral.md) for the adjoint ambient group. The source may be semisimple or its torus map may be injective on geometric cocharacters. `LiePinnedIntegral.coverRoots` uses the inclusion of the source root lattice into the ambient character lattice, together with the prescribed action on the source characters. The ambient splitting over the inertia fixed field and `LiePinnedCoverLevi.pin_eq_one` give `cover_pin_unramified`.

## The character and the action

For a matched diagram with its folding, `DiagramLeviRoots`, transfer roots and compatible Galois data, fix a pinned splitting of the covering centralizer. `DiagramTorusMatch.leviCoverTorusCharacter` is a homomorphism to the complex units on the intersection of the image of the rational ambient pinned torus with the integral points of the group. `leviCoverTorusConjugation` gives the corresponding rational Lie automorphisms. Both use `fromPinned`, which leaves each rational point unchanged.

For the rational Lie orbit factor $d$ of that splitting, `cover_torus_transformation_of_levi` gives both

$$
 d(e_g Y)=\chi(g)d(Y),\qquad d(e_g^{-1}Y)=\chi(g)^{-1}d(Y).
$$

Here $e_g$ is `leviCoverTorusConjugation` and $\chi$ is `leviCoverTorusCharacter`. The two equations specialize `rationalFactor_conjugation_of_levi` to the ambient characters of the actual torus. `pin_weights` recovers the source action on characters from the pinned splitting and `equivariant` compares the model coordinates with Galois transport.

Suppose also that the first root test holds and the barred based action on inertia is nontrivial. Then `leviCoverTorusCharacter_ne_one` proves $\chi\ne 1$. The ambient splitting over the inertia fixed field gives both the ambient and source unramified actions. The integral inertia detection theorem `ramified_character_of_levi` now applies, and surjectivity of `fromPinned` brings its witness to the rational torus. `exists_cover_torus_multiplier_of_levi` chooses one such point for all $Y$.

## Geometric lifts

`LiePinnedCoverLevi.Lift` describes the geometric points behind the action `leviCoverTorusConjugation`. For an element of the rational ambient torus integral in the given model, it specifies a geometric point $t$ above that element and a geometric point $s$ of the source pinned torus such that
$$
\alpha(s)=(\iota\alpha)(t)\qquad(\alpha\in Q_M).
$$
Here $\iota$ is the inclusion from `LiePinnedCoverLevi`. The comparison concerns the Levi root lattice only. No rationality or integrality of $s$ is required.

`exists_root_lift` extends the right side to the full character lattice of the source by `Ngo.Local.imageDual` applied to the injective root lattice inclusion over an algebraically closed field. Split-torus evaluation realizes this functional. `lift_nonempty` first uses `mem_range_includePoint` to obtain $t$ and then applies this construction.

`DiagramTorusMatch.extend_leviCoverTorusConjugation` identifies the scalar extension of the rational action on each Lie vector with conjugation by the image of **any** such $s$. The character values identify $s$ with a point of the splitting chart. The integral coordinates identify the given element with the values at $t$. Their restrictions agree by the lifting equation, so `adjointTorus_roots` gives the required class modulo the centre, to which `extend_conjugation` applies.
