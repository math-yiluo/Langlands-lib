# Closedness of regular toral rational adjoint orbits: proof

Module `Langlands.Endoscopy.Weighted.ToralOrbitClosedProof` proves
`Langlands.Endoscopy.Weighted.RationalLie.ToralOrbitClosedStatement` (module
`Langlands.Endoscopy.Weighted.ToralOrbitClosed`) as the theorem
`Langlands.Endoscopy.Weighted.RationalLie.toralOrbitClosed`.

Let `F` be a nonarchimedean local field of characteristic zero, `G` a connected reductive group
over `F`, and `x` a Lie vector whose full scheme centralizer `Lie.elementCentralizer G x.toMul` is
represented by a maximal torus `t : S ⟶ G`. The statement asserts that the rational adjoint
orbit of `x` is closed in the module topology on the Lie algebra. The proof does not use the
hypothesis `lieDiscriminant F x ≠ 0`.

The proof moves the problem into coordinates. Let `c = Lie.finiteCoordinates G` be the natural
finite coordinates of the Lie algebra, `e = Lie.coordinateEquiv c F` the coordinate isomorphism
onto `Fin d → F`, and `ρ = Lie.adjointRepresentation c` the adjoint representation in these
coordinates, acting on the coefficient space `X = MatrixRepresentation.coefficientSpace (Fin d) F`
through `ρ.schemeAction`. The Lie vector `x` becomes a rational point of `X`, fixed by the torus,
and the general closedness theorem `TorusFixedOrbit.isClosed_range_act_of_torus` (module
`Langlands.Endoscopy.Weighted.ToralOrbitRational`) applies.

## Coordinates and continuity

`ΓSpecIso_hom_scalarMap` computes the structure scalars on the identity test:
`(Scheme.ΓSpecIso R).hom (scalarMap (Over.mk (𝟙 (Spec R))) r) = r`.

`continuous_constantCoefficientPoint` shows that `v ↦ constantCoefficientPoint v` is continuous
from `n → F` to the rational points of the coefficient space with `rationalPointTopology`.
By `isEmbedding_rationalPointEvaluation`, it suffices that each global coordinate function `a`
of the affine space gives a continuous function `v ↦ a(constantCoefficientPoint v)`. Through
`AffineSpace.SpecIso`, the function `a` is the image of a polynomial `p` under
`eval₂Hom` with the structure scalars and the coordinates `AffineSpace.coord`
(`AffineSpace.SpecIso_hom_appTop`). Induction on `p` (`MvPolynomial.induction_on`) finishes:
a constant `r` evaluates to `r` (`MatrixRepresentation.scalarMap_comp` and
`ΓSpecIso_hom_scalarMap`), the coordinate indexed by `i` evaluates to `v i`
(`coefficientCoordinates_coefficientPoint`), and sums and products of continuous functions are
continuous.

## The Lie point and its equivariance

`liePoint G y = constantCoefficientPoint (e y)` is the rational point of `X` attached to a Lie
vector `y`. `liePoint_injective` holds because the coordinates of `liePoint G y` are the
structure scalars of `e y`, and `e` is injective.

`act_liePoint` shows `ρ.schemeAction.act g (liePoint G y) = liePoint G (g • y)` for every
rational point `g` of `G`. By `coefficientCoordinates_act`, the coordinates of the left side are
`ρ.pointMatrix _ g *ᵥ` the coordinates of `liePoint G y`. Applying `Scheme.ΓSpecIso` entrywise
(`RingHom.map_mulVec`) turns this matrix into `ρ.rationalMatrix g`. Then
`MatrixRepresentation.rationalMatrix_eq_affineMatrix` and `Lie.adjointRepresentation_affineAction`
give `ρ.rationalMatrix g *ᵥ e y = e (g • y)`. This is the computation in
`adjoint_continuous`.

## The theorem

In `toralOrbitClosed`, the point `v = liePoint G x` is fixed by every point of the torus.
For a point `s` of `S`, the point `s ≫ t` lies in `SubgroupFunctor.range t`, which equals
`Lie.elementCentralizer G x.toMul` by the representability hypothesis. That centralizer is the
stabilizer of `v` under `ρ.schemeAction`
(`Lie.elementCentralizer_eq_adjointRepresentation_stabilizer`). Membership in the stabilizer is
the fixedness equation (`SchemeAction.mem_stabilizer`). So
`TorusFixedOrbit.isClosed_range_act_of_torus` shows that `G(F) • v` is closed among rational
points of `X`.

By `act_liePoint` and `liePoint_injective`, the adjoint orbit of `x` is the preimage of
`G(F) • v` under `liePoint G`. The map `liePoint G` is continuous for the module topology: it is
`continuous_constantCoefficientPoint` composed with the linear map `e`, which is continuous by
`IsModuleTopology.continuous_of_linearMap`. Hence the orbit is closed.
