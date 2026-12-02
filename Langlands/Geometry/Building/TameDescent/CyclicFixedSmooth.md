# Smooth fixed subgroups of finite cyclic actions

`CyclicFixedSubgroupSmoothStatement` concerns a smooth affine group scheme \(H\) over a
commutative Noetherian ring \(R\) and an action of a finite cyclic group \(\Theta\) on \(H\)
by group scheme automorphisms. If \(|\Theta|\) is a unit in \(R\), there is a closed
smooth subgroup of \(H\) representing the \(\Theta\)-fixed points on every test scheme
over \(R\).

Kaletha and Prasad use closed smooth fixed subgroups over the integers of a maximal
unramified extension in §12.2.3(1), printed p. 440 (PDF p. 471), under the standing
assumption that \(p\) does not divide \(|\Theta|\). The statement here isolates the
cyclic case over a Noetherian base with the order invertible. The use of such a fixed
subgroup in Moy–Prasad descent is part of Proposition 12.8.5, printed pp. 462–463
(PDF pp. 493–494), with the hypothesis order in the authors' corrections of
1 November 2024, PDF p. 48.

For any test point \(x\), the elements of \(\Theta\) fixing \(x\) form a subgroup.
If that subgroup contains a generator, it is all of \(\Theta\). The theorem
`isFixedPointRepresentation_iff_endomorphismFixed` thus identifies the fixed
functor of a cyclic action with the equalizer for one endomorphism.
`cyclicFixedSubgroupSmooth` uses `endomorphismFixedSubgroup_isClosedRepresentable`
to obtain its closed representative. An affine group is separated, as required
by the equalizer construction.

`smooth_of_isFixedPointRepresentation` applies to any already represented closed
fixed subgroup of a finite action. Affineness and finite type follow by composing
the closed immersion with the affine smooth structure map of \(H\). To prove
formal smoothness, let \(B\) be an \(R\)-algebra and \(I\) a square-zero ideal of \(B\).
A fixed point of \(H(B/I)\) corresponds to an invariant coordinate algebra map
\(f\colon A\to B/I\), with \(A=\mathcal O(H)\). Smoothness gives a lift
\(g\colon A\to B\). Each difference
\(\delta_t(x)=g(\sigma_t(x))-g(x)\) belongs to \(I\), where \(\sigma_t\) is
the coordinate action of \(t\). Since \(I^2=0\), \(\delta_t\) satisfies the
Leibniz identity with coefficients given by \(g\). Consequently
\[
 k(x)=g(x)+|\Theta|^{-1}\sum_{t\in\Theta}\delta_t(x)
\]
is an algebra map lifting \(f\). It equals the average of the maps \(g\circ\sigma_t\)
as a function, so permutation of the summands proves invariance.
The represented fixed-point condition gives a lift through the closed subgroup,
and monicity verifies its reduction. Finite type over the Noetherian base gives
finite presentation. The affine smooth-coordinate comparison then gives
smoothness of the closed subgroup.
