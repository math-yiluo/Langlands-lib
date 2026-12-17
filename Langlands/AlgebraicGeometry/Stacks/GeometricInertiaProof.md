# Finite geometric arrow sets

`Langlands.AlgebraicGeometry.Stacks.geometricInertia` proves
[`GeometricInertiaStatement`](GeometricInertia.md). Let \(F\) be a
Deligne–Mumford stack over \(S\) with quasi-compact diagonal. Put
\(B=\operatorname{Spec}K\) for an algebraically closed field \(K\), fix
\(B\to S\), and take objects \(x,y\) over this map. We prove finiteness
of \(\operatorname{Hom}(x,y)\), allowing the arrow set to be empty.

## From arrows to an étale fibre

Choose the presentation \(U\to F\) supplied by `IsDeligneMumford`, with
chart object \(\xi\). Write \(P_x=U\times_F x\) and \(P_y=U\times_F y\)
for its point-fibre presheaves over \(B\). The presentation gives a
scheme chart of \(P_x\) whose composite to \(B\) is étale and surjective.
This scheme is nonempty and locally of finite type over \(K\), so
`ClosedRationalPoints.exists_rationalPoint_mem` applied to the entire
scheme gives a rational point. Its image in \(P_x(K)\) gives a lift
\((u,\alpha:u^*\xi\simeq x)\) in `exists_lift`.

Let \(H=\texttt{diagonalFiber}\ F\ x\ y\). On each test over \(B\),
`embedFiber` restricts the chosen lift and sends an arrow \(h\) to the
pair given by the restricted chart map and the composite of the restricted
\(\alpha\) with \(h\). Every arrow here is invertible since the fibres are
groupoids. In `compose_restrict` the pseudofunctor comparisons at the
intermediate object cancel, giving compatibility with restriction.
Cancelling the first isomorphism in the composite proves injectivity on
each test. Finally, `arrowEquiv` identifies \(\operatorname{Hom}(x,y)\)
with \(H(K)\) using `presheafHomObjHomEquiv` and the unit of the iterated
slice equivalence.

## Bounding the image

`compact_atlas` tests quasi-compactness of the structural morphism of the
space representing \(H\) at the identity of the affine base \(B\). The
first projection of this pullback is an isomorphism. Transporting the
resulting chart gives a surjective étale map \(a:D\to H\) with \(D\)
quasi-compact. The presentation at \(y\) gives a surjective étale chart
\(b:V\to P_y\) with \(V\) étale over \(B\).

In `finite_sections`, pull \(b\) back along \(D\to H\to P_y\). This
produces a scheme étale and surjective over \(D\).
`SpaceFilteredPoints.exists_affine_refinement` chooses an affine scheme
\(Z\) mapping to this pullback and still étale and surjective over \(D\).
It uses a finite subcover of \(D\) by the open images of affine opens.
Thus we have a surjective étale map \(c:Z\to H\) and a map \(v:Z\to V\)
whose composites to \(P_y\) agree.

By `locallyQuasiFinite_of_etale`, the fibre of \(V\to B\) over the unique
point of \(B\) is discrete, so \(V\) itself is discrete. The image of the
quasi-compact scheme \(Z\) in \(V\) is therefore finite. Two rational
points of \(V\) with the same underlying point agree by
`ext_of_apply_closedPoint_eq`. Hence \(v(Z(K))\) is finite (`finite_image`).
Every element of \(H(K)\) lifts through \(c\) by
`exists_lift_atlas_algClosed`, so its image in \(P_y(K)\) belongs to
\(b(v(Z(K)))\). Injectivity now gives the conclusion. The argument uses
quasi-compactness only for the diagonal fibre and requires no bound on
the size of the presenting scheme \(U\).
