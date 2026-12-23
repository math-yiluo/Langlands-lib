# Integral Kostant root maps

The module proves that, for a reductive integral model with a split maximal torus, the
Kostant root maps of a split pinning of the generic fibre are integral at the points `±1`,
provided the pinned root vector is primitive in the Lie lattice. The supporting lemmas come
first.

## Supporting lemmas

- `OppositePower.HasCorootGaussRelation.baseChange`: the coroot Gauss relation between two
  opposite root maps `xp`, `xm` (for a split torus `i` and a cocharacter `ν`) is preserved by
  base change of the coefficient ring. It is checked on points through
  `baseChangePointsEquiv`, which is multiplicative and commutes with root points, torus
  points and cocharacter points.
- `LocalSplitCell.comp_groupHom_hom_inv`, `comp_groupHom_inv_hom`, `charValue_congr_comp`:
  for an isomorphism `e` from a split torus `𝔾ₘ^I` to a torus `T` over a field, the points
  of `e.hom` and `e.inv` are inverse, and a character transported by `e` takes the original
  values.
- `relationOver_of_hasCorootGaussRelation`: a coroot Gauss relation for the split torus
  `e.hom ≫ i` is the rank-one relation `RootCell.RelationOver` for `i` and the transported
  cocharacter.
- `isTorusEquivariant_of_transport` and `equivariant_of_isTorusEquivariant`: equivariance
  of a map `𝔾ₐ ⟶ G` for `e.hom ≫ i` with weight `m` is the same as equivariance for `i` with
  the transported character.
- `isTorusEquivariant_scaleHom`, `fieldRootPoint_scaleHom`: composing a map `𝔾ₐ ⟶ G` with
  the scaling `c ↦ s c` keeps it equivariant, and its value at `z` is the value of the
  original map at `s z`.
- `LocalSplitRootBaseChange.baseChangeRoot_eq_bigCell`: the two base changes of a map from
  `𝔾ₐ` defined in `LocalSplitRootBaseChange` and `LocalSplitBigCell` agree, since both have
  the same base change of points.

## The main theorem

`PinnedOrbit.kostantRootPoints_mem_integralPoints`. Let `R` be a local domain with fraction
field `K`, `N` a reductive integral model over `R` of a group `G` over `K`, and `j` a closed
fibrewise maximal split torus `𝔾ₘ^I ⟶ N.group`. Let `p` be a split pinning of `G` and `e`
an isomorphism from `𝔾ₘ^I` over `K` to the torus of `p` with
`N.genericSplitTorusHom j = e.hom ≫ p.inclusion`. Assume `2 ≠ 0` in `K`. Let `r` be Kostant
root maps of `p` with all coefficients `1` and `a` a simple root of `p`. Assume the pinned
vector `e_a` is primitive: `z • e_a` lies in the Lie lattice of `N` exactly when `z ∈ R`.
Then the points `x_a(1) = r.pos a (1)` and `x_{-a}(-1) = r.neg a (-1)` lie in
`N.integralPoints`.

No valuation on `R` is used; locality of `R` enters only through the maximal ideal in step 6.

### Proof

1. `localSplitDataOfFibrewiseMaximalTorus` gives a root datum `P` of `N.group` for `j`, in
   coordinates on `ℤ^I`. Its generic fibre is a root datum for `N.genericSplitTorusHom j`
   (`isRootDatumOf_genericSplitTorusHom`).
2. Transported along `e` (`torusTransport`), it is a root datum of `G` for the torus of `p`.
   `rootDatumUniqueness` matches it with `p.rootDatum` by a bijection `σ` of the root
   indices. With `β = σ⁻¹ a`, the root and coroot of `β` are transported to the root and
   coroot of `a`.
3. `LocalRootGroup.exists_rootParametrization` gives integral root parametrizations `xp` of
   `β` and `xm` of `-β`. `exists_unit_oppositeNormalization` gives a unit `d` of `R` such
   that `xp` and `(d ·) ≫ xm` satisfy the coroot Gauss relation.
4. Base change to `K` and the transport lemmas above show: the generic maps
   `X_+ = N.genericRootHom xp` and `X_- = (δ ·) ≫ N.genericRootHom xm`, with `δ` the image of
   `d`, are equivariant for `p.inclusion` with weights `±a` and satisfy the rank-one relation
   along the coroot of `a`.
5. `PinnedOrbit.linked_scale` gives a scalar `s ∈ K` with `dX_+(1) = s • e_a` and
   `d(r.neg a)(1) = s • dX_-(1)`.
6. The tangent vector of `xp` lies in the Lie lattice and maps to `dX_+(1) = s • e_a`
   (`lieMap_targetMap_gaEpsilon`). By primitivity `s` is the image of some `s₀ ∈ R`. The
   element `s₀` is a unit: otherwise `s₀` lies in the maximal ideal, and the tangent vector
   of `xp` equals `s₀ • Y` with `Y` the lattice vector over `e_a`. That contradicts
   `targetMap_ne_smul_of_mono`, since `xp` is a monomorphism.
7. `exists_scalar_of_equivariant` writes `r.pos a = (c ·) ≫ X_+` and
   `r.neg a = (c' ·) ≫ N.genericRootHom xm`. Comparing tangent vectors with the normalization
   `d(r.pos a)(1) = e_a` of Kostant root maps gives `c s = 1`, so `c` is the image of the
   unit `s₀⁻¹`. Comparing with step 5 gives `c' = s δ`; the tangent vector of `X_-` is
   nonzero because its bracket with `dX_+(1)` is the nonzero coroot vector (`h_a ≠ 0` as
   `2 ≠ 0`). Hence `x_a(1)` and `x_{-a}(-1)` are values of the integral maps `xp`, `xm` at
   elements of `R`, and `genericRootValue_mem_integralPoints_iff` shows that they are
   integral points.
