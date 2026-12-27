# The integral target of unramified diagonalization

Write $L$ for the inertia fixed field in a separable closure $K$ of the
nonarchimedean local field $F$. For an affine group $G$ over $F$,
`RationalLie.unramifiedImage` extends a Lie vector of $G_L$ to $K$ and
uses the tangent base change isomorphism to view it in the Lie algebra
of $G$ with coefficients in $K$.

`RationalLie.mem_unramifiedLattice_of_image` assumes $G$ is locally of
finite type and $B$ is a smooth integral model. If this image belongs to
the geometric lattice of $B$, then the original vector belongs to the
Lie lattice of the unramified base change. Indeed `LocalModel.integralBasis`
gives integral vectors spanning the rational Lie algebra and a geometric
coordinate isomorphism in which the lattice is detected by nonnegative
valuations. Tensor product induction shows that the extensions of these
vectors span over $L$. Compatibility of the two scalar extensions identifies
the coefficients of such an expansion with the geometric coordinates.
Thus the coefficients lie in the integers of $L$, and the extended vectors
are integral by `RationalLie.extend_mem_unramifiedLattice_iff`.

For `C : LocalLevi π ρ S` and `A : C.ToralModel`, `A.diagonal_mem` applies
this criterion to the conjugate of a rational Levi Lie vector by an
$L$-point that diagonalizes it geometrically. When all character values of
the toral parameter have nonnegative valuation, the geometric image is
integral by `A.toral_mem` and the compatibility of adjoint action with base
change. This gives the required integral target over $L$.

In the unit-discriminant argument of Halleck-Dubé, Lemma 16.17(1),
pp. 155–156, `LocalLieFamily.unramified_of_unitSteps` combines this with
`LocalLieFamily.pinned_unramified`. It assumes prime characteristic prime
to the ambient Weyl group order, reflection closure of the Levi root set,
an integral regular parameter with unit values on all Levi roots, and
integrality of `U.unitSteps` in the geometric model. It then gives
`A.UnramifiedDiagonalization` for the pinned family representative,
including both integral target and integral Galois defects.
