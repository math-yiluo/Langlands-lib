# Geometric lifts of the integral torus action on a covering Levi

The [root comparison for a covering Levi](../DiagramLeviRoots.md) requires every symmetric root to lift.
The [full root cover](../DiagramLieTorusLift.md) lifts every root.

`LiePinnedLevi.Lift` describes the geometric points behind the action in [the integral torus action](DiagramLieIntegral.md). For an element of the rational ambient torus integral in the given model, it specifies a geometric point $t$ above that element and a geometric point $s$ of the source pinned torus such that
$$
\alpha(s)=(\iota\alpha)(t)\qquad(\alpha\in Q_M).
$$
Here $\iota$ is the inclusion from `LiePinnedLevi`. The comparison concerns the Levi root lattice only. No rationality or integrality of $s$ is required.

`exists_root_lift` extends the right side to the full character lattice of the source by `Ngo.Local.imageDual` applied to the injective root lattice inclusion over an algebraically closed field. Split-torus evaluation realizes this functional. `lift_nonempty` first uses `mem_range_includePoint` to obtain $t$ and then applies this construction.

`DiagramTorusMatch.extend_leviTorusConjugation` identifies the scalar extension of the rational action on each Lie vector with conjugation by the image of **any** such $s$. The character values identify $s$ with a point of the splitting chart. The integral coordinates identify the given element with the values at $t$. Their restrictions agree by the lifting equation, so `adjointTorus_roots` gives the required class modulo the centre, to which `extend_conjugation` applies. By injectivity of scalar extension, `leviTorusConjugation_eq_iff` characterizes the rational output using only the lift and the input vector. This gives independence of the auxiliary chart for fixed pinned data, Levi inclusion and integral point.
