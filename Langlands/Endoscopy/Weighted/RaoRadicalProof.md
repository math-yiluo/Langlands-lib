# Proof of filtered exponential coordinates and Haar measure on the outer radical

`raoRadical` proves `RaoRadicalStatement` of
`Langlands.Endoscopy.Weighted.RaoRadical`. Fix `R : RadicalOrbit F S` over a
nonarchimedean local field `F` of characteristic zero, and suppose the rational
points of `R.G` form a topological group in the point topology. The proof builds
the coordinates `E` from unitriangular coefficients of the outer radical. It
transports them to the rational points of the radical inside `R.G`. Then it checks
the conditions of `RadicalOrbit.FilteredExp` and the measure statement. It relies
on `Langlands.Endoscopy.Weighted.RaoRadicalCoordinates` for the exponential
coordinates on a unipotent group.

## The radical and its coordinates

Let `U = Dynamic.Affine.unipotentScheme R.χ` and let
`iU = Dynamic.Affine.unipotentHom R.χ` be its inclusion. This is a closed subgroup
(`Dynamic.Affine.isClosedSubgroup_unipotentHom`) representing the dynamic unipotent
subgroup functor `Dynamic.unipotent R.χ`
(`Dynamic.Affine.isRepresentedBy_unipotentHom`). The structure map of `U` factors
through the closed immersion into the smooth group `R.G`, so `U` is locally of
finite type. `dynamicUnipotentUnipotence` shows that `U` is unipotent. Its Hopf
algebra is finitely generated (`AffineCoordinates.algebraFiniteType`), so
`Algebra.GradedHopf.exists_unitriangular_matrixCoefficients` gives unitriangular
matrix coefficients `K` of some size `d`.

The radical space `radicalSpace R.χ` is by definition the range of the
differential `Lie.targetMapLinear iU F`, which is injective
(`Lie.targetMapLinear_injective`). So `LinearEquiv.ofInjective` followed by the
coordinates of `R.basis` is a linear isomorphism `c` from the Lie algebra of `U` to
`Fin R.n → F`. For each `x`, the vector `v x = R.basis.equivFun.symm x` of the
statement equals `Lie.targetMapLinear iU F (c.symm x)`.

`UnitriangularCoefficients.exists_expCoord` applied to `K` and `c` gives a
homeomorphism `E₀` onto the rational points of `U` with their point topology.
`rationalPointSubgroupHomeomorph` identifies those rational points with the
subgroup `RationalPoint.unipotent R.χ` of rational points of `R.G`. It is an
isomorphism of groups and a homeomorphism for the subspace topology of
`rationalPointTopology`, and it sends `p` to `p ≫ iU.hom.hom`. The coordinates are
`E = E₀` followed by this identification. Because the identification is
multiplicative, `E.symm (E x * E y) = E₀.symm (E₀ x * E₀ y)`. So the inverse
property, the polynomial group law and the triangularity along a flag pass from
`E₀` to `E` unchanged.

## The exponential condition

`UnitriangularCoefficients.isLieExponential_expPoint` needs a uniform additive
group structure that induces the topology of `F`, and nonarchimedean
multiplication. The proof uses the normed field structure
`Langlands.LocalGalois.localNormedField F`, whose topology is the given topology
by definition, together with `LocalExp.local_nonarchimedean`. The result
`IsLieExponential U (c.symm x) (E₀ x)` is then pushed along `iU` by
`IsLieExponential.map` (`Langlands.Endoscopy.Weighted.ExponentialNaturalityProof`).
This gives `IsLieExponential R.G (v x) (E x)`, because `rationalPoints.map iU`
composes with `iU.hom.hom`.

## Inverse Levi conjugation

Take `g` in `RationalPoint.levi R.χ` and let `a` be the rational point `g⁻¹`.
Since `a` centralizes `R.χ`, the inner automorphism `R.G.innerIso a` fixes `R.χ`
(`Dynamic.comp_innerIso_hom_eq_of_mem_centralizer`). So it restricts to an
automorphism `α` of `U` with `α ≫ iU = iU ≫ (R.G.innerIso a).hom`
(`Dynamic.unipotentAutomorphism`, `Dynamic.unipotentAutomorphism_hom_comp`). The
linear map is `A = c ∘ dα ∘ c⁻¹`.

- On the Lie algebra, the differential of a composite is the composite of the
  differentials. So `v (A x)` is the differential of `R.G.innerIso a` applied to
  `v x`. The private lemma `adjoint_eq_target` of `ExponentialNaturalityProof`
  identifies that differential with the adjoint action `a • ·`.
- On points, `exists_expCoord` gives `E₀ (A x) = rationalPoints.map α (E₀ x)`.
  Composing with `iU` and using the same square, `E (A x)` is the image of
  `E x` under the inner automorphism. `rationalPoints_map_innerIso` makes this
  `a * E x * a⁻¹`, which is `RationalPoint.leviConj R.χ g⁻¹ (E x)` by
  `RationalPoint.leviConj_apply_coe`.
- The flag for `α` from `exists_expCoord` has `W 0 = ⊤` and `W d = ⊥`. It is
  stable under `A` and makes the group law triangular. Its length is the matrix
  size `d`, which does not depend on `g`.

## Haar measure

`isAddHaarMeasure_map_symm_of_filtered` covers a topological group `H` with a Haar
measure `ν` and coordinates `E : (Fin m → F) ≃ₜ H` for which the group law is
triangular along a finite flag, with linear part addition on each step. It shows
that `ν.map E.symm` is an additive Haar measure. Translation by `t` in coordinates
is conjugate under `E` to the continuous map `h ↦ E (t + E.symm h)`. That map is
triangular along the flag with linear part the identity. So
`SimultaneousTransfer.ParabolicChart.map_of_filtered` shows that it preserves `ν`,
since the determinant of the identity is `1`. Hence `ν.map E.symm` is invariant
under translations. It is finite on compacts and positive on open sets because `E`
is a homeomorphism. In the main proof this is applied with the flag of the
identity automorphism of `U`. The rational points of `R.G` carry the Borel
structure, and the radical carries the subspace structure, which is its Borel
structure.

`exists_prod_measurableEquiv` then builds `e`. It applies `E.symm` to the last
factor of `((α → F) × (β → F)) × H` and composes with the continuous linear
equivalence `ContinuousLinearEquiv.sumPiEquivProdPi`, which merges the three blocks
into functions on `(α ⊕ β) ⊕ Fin m`. On `((x, y), E z)` this gives
`Sum.elim (Sum.elim x y) z`. Let `dx`, `τ` be additive Haar measures and `du` a
σ-finite Haar measure. The product `(dx.prod τ).prod (du.map E.symm)` is an additive
Haar measure, and so is its image under the linear equivalence
(`ContinuousLinearEquiv.isAddHaarMeasure_map`). This image is the measure `dz`,
and `e` sends `(dx.prod τ).prod du` to it. No normalization of the incoming Haar
measures is used.
