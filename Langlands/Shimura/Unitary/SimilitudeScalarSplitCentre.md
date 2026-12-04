# Positive real scalars in the split centre of the Harris similitude group

Let `D : CentralSimpleUnitaryData E K A n` be the central simple algebra
data of `Langlands.Shimura.Unitary.CMData`, `D.rationalInvolution` the
involution of the `ℚ`-algebra `A` obtained by restriction to `ℚ`, and `GG`
its similitude group, with points
`GG(S) = { (g, c) ∈ (S ⊗_ℚ A)ˣ × Sˣ : g σ(g) = c }` over a commutative
`ℚ`-algebra `S`. The module
`Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints` identifies the
adelic points `AdelicGroupPoints ℚ D.rationalGroupScheme` of the group
scheme with the product `D.AdelicPoints = GG(ℝ) × GG(𝔸_f)` through the
isomorphism of topological groups `D.adelicPointsContinuousEquiv`.

In the theory of automorphic forms on `GG` one divides by the subgroup
`A_G` of the adelic points: the identity component of the real points of the
maximal `ℚ`-split torus in the centre. The Library's version is
`RestrictionSplitCentre.canonicalSubgroup ℚ G`
(`Langlands.Global.AdelicRestrictionSplitCentreCanonical`), the positive real
points of a chosen split component of the Weil restriction `Res_{F/ℚ} G`
(here `F = ℚ`), and `canonicalRationalSubgroup ℚ G` is
the subgroup it generates together with the rational points. This module shows
that, when `A` is a division algebra, `A_G` contains the positive real scalars
of `GG(ℝ)`. Consequently a function on `GG(𝔸)` that is left invariant under
`A_G G(ℚ)` is right invariant under these scalars, because they are central.

## Statements

* `AlgebraInvolution.pointsMap_scalarSimilitude`: for an involution `σ` of
  an `R`-algebra and a map `f : S → T` of commutative `R`-algebras,
  coefficient change `σ.pointsMap f` sends the scalar similitude
  `(z, z²)` of a unit `z ∈ Sˣ` to the scalar similitude of `f(z)`.
* `AlgebraInvolution.SchemeModel.affinePointsEquiv_scalarTorus`: over a
  field `k`, the scalar torus `scalarTorus b σ : 𝔾_m → GG`
  (`Langlands.Shimura.Unitary.SimilitudeScalarTorus`) on points over a
  `k`-algebra `B` sends a point `y` of `𝔾_m(B)` to the scalar similitude of
  its unit `Gm.affineUnitsEquiv y ∈ Bˣ`, read through the comparison
  `affinePointsEquiv` of group-scheme points with similitudes.
* `D.realScalar t ht : D.rationalInvolution.Points ℝ`: for a real number
  `t ≠ 0`, the scalar similitude `(t, t²)` of `GG(ℝ)`.
* `adelicPointsContinuousEquiv_symm_realScalar_mem_canonicalSubgroup`:
  assume `D.IsDivision` (every nonzero element of `A` is a unit,
  `Langlands.Shimura.Unitary.DivisionCondition`). For real `t > 0`, the
  adelic point with archimedean component `D.realScalar t` and finite
  component `1`, transported to the group-scheme model by
  `D.adelicPointsContinuousEquiv.symm`, lies in
  `canonicalSubgroup ℚ D.rationalGroupScheme`.
* `apply_mul_realScalar_eq_of_isLeftInvariantUnder`: assume
  `D.IsDivision`. Let `f : D.AdelicPoints → ℂ` be a function whose pullback
  `f ∘ D.adelicPointsContinuousEquiv` is left invariant under
  `canonicalRationalSubgroup ℚ D.rationalGroupScheme`
  (`Automorphic.GroupSchemeFunctions.IsLeftInvariantUnder`). Then for every
  real `t > 0` and every `p = (p_∞, p_f)`,
  `f (p_∞ · D.realScalar t, p_f) = f p`.

## Proof

The coefficient-change formula is checked on the two coordinates of a
similitude. For the scalar torus, the points of `scalarTorus b σ` over an
arbitrary test scheme are scalar similitudes (`scalarTorus_points`). For an
affine test scheme `Spec B` the comparison
`Corepresented.map_affineSectionsIso_pointsEquiv` relates these points to
the affine ones through the isomorphism of global sections with `B`, and
`GeneralLinear.gm_pointsEquiv_eq_affinePointsEquiv` does the same for
`𝔾_m`. The two section isomorphisms cancel.

For the split centre, `SchemeModel.scalarTorus_isSplitComponent`
(`Langlands.Shimura.Unitary.DivisionSimilitudeSplitCentre`) shows that, for a
division algebra, the scalar torus is a split component of `GG`. Hence
`imageSubgroup_eq_canonicalSubgroup` identifies `A_G` with the image under
the scalar torus of the subgroup `PositiveRealTorus.intrinsicSubgroup` of
`𝔾_m(𝔸)`: the points all of whose characters take values in the positive
real ideles. Take `y ∈ 𝔾_m(𝔸)` to be the point whose unit is the positive
real idele `PositiveRealIdeles.full ℚ t`. Every character of `𝔾_m` is an
integer power of the identity (`eq_gmEndEquiv_zsmul`), so `y` lies in that
subgroup. The image of `y` is the scalar similitude of this idele. Its
archimedean component is `t` under `ℝ ≅ ℚ_∞`, and its finite component is
`1`. So the projections to `GG(ℝ)` and `GG(𝔸_f)` are `D.realScalar t` and
`1`.

The invariance statement follows. The point `(D.realScalar t, 1)` lies in
`A_G ⊆ A_G G(ℚ)`. Left translation by it multiplies the archimedean
component on the left by a scalar similitude. Scalar similitudes commute with
every similitude (`scalarSimilitude_commute`), so this is the same as right
multiplication by the scalar.
