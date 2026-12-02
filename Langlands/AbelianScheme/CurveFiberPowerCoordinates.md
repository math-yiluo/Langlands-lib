# Coordinates on fibre powers

The module `Langlands.AbelianScheme.CurveFiberPowerCoordinates` adds coordinates
to the fibre powers `AlgebraicGeometry.fiberPower f d` of the `weil-conjectures`
package (file `WeilConjectures/AlgebraicGeometry/Hilbert/CurvePower.lean`). For
`f : X ⟶ S` that package defines `X^d = X ×_S ⋯ ×_S X` as an object of
`Over S` by recursion, `X^0 = S` and `X^{d+1} = X^d ×_S X`, with the
projections `fiberPowerFst f d : X^{d+1} ⟶ X^d` and
`fiberPowerSnd f d : X^{d+1} ⟶ X`. For a `T`-point `p` of `X^d` it also
defines the ideal sheaf `fiberPowerGraphSum f p` on `X ×_S T`. At each step
it multiplies the ideal sheaf for `p ≫ fiberPowerFst` by the graph ideal of
the last coordinate.

## Contents

The coordinate constructions work for any morphism `f : X ⟶ S`.

- `fiberPowerProj f d i : (fiberPower f d).left ⟶ X` is the `i`-th coordinate,
  for `i : Fin d`. The last coordinate of `X^{d+1}` is `fiberPowerSnd f d`.
  The earlier coordinates come from composing `fiberPowerFst f d` with the
  corresponding projections of `X^d`
  (`fiberPowerProj_last`, `fiberPowerProj_castSucc`). Every coordinate lies
  over `S`, so `fiberPowerProj f d i ≫ f = (fiberPower f d).hom`
  (`fiberPowerProj_comp`).
- `fiberPowerTuple f d x hx : T ⟶ fiberPower f d` is the `T`-point of `X^d`
  with coordinates `x : Fin d → (T.left ⟶ X)`, for `T : Over S` and
  `hx : ∀ i, x i ≫ f = T.hom`. `fiberPowerTuple_proj` says that its `i`-th
  coordinate is `x i`. `fiberPower_hom_ext` says that two morphisms into `X^d`
  with the same coordinates are equal.
- In `fiberPowerGraphSum_eq_prod`, for `p : T ⟶ fiberPower f d`,
  `fiberPowerGraphSum f p` is the product over `i : Fin d` of the ideal sheaves
  `Scheme.Hom.ker` of the graphs
  `pullback.lift (p.left ≫ fiberPowerProj f d i) (𝟙 T.left) _ : T.left ⟶ X ×_S T`
  of the coordinates of `p`. Each recursion step uses `Fin.prod_univ_castSucc`
  to split off the last factor.

Over a field, the fibre powers of `c : C ⟶ Spec k` inherit the following properties.

- The instances `locallyOfFiniteType_fiberPower` and
  `isLocallyNoetherian_fiberPower` apply when `c` is locally of finite type. Then so is
  `(fiberPower c d).hom`, and `(fiberPower c d).left` is locally noetherian.
- The instance `isIntegral_fiberPower` shows that `(fiberPower c d).left` is
  integral if `c` is geometrically integral, flat and locally of finite
  presentation. The induction step uses Mathlib's instance that
  `X ×_S Y` is integral when `Y ⟶ S` is geometrically integral, flat and
  universally open and `X` is integral and locally noetherian (file
  `Mathlib/AlgebraicGeometry/Geometrically/Integral.lean`). Flat morphisms
  locally of finite presentation are universally open.

## Mathematical origin

These are the standard coordinates of an iterated fibre product. For a
smooth separated curve, the product formula computes the ideal sheaf of the
divisor `Σᵢ [pᵢ] = Γ_{p₁} + ⋯ + Γ_{p_d}`. The general formula comes from the
recursive definition and uses the kernel ideal of each graph morphism.
