# Admissibility and continuity of towers over sufficiently small levels

This internal module proves two consequences of the fixed-vector comparison for
the colimit over sufficiently small levels: admissibility, given finiteness at
every level, and continuity of the Galois action on fixed vectors, given
continuity at every level.

## Setting

`B` is a finite-dimensional `ℚ`-algebra with an involution `σ`, and the levels
are the sufficiently small compact open subgroups of the opposite group
`G(A_f)ᵐᵒᵖ` (the category `σ.SmallLevelCategory`). `F` is a level-trivial
presheaf (`IsLevelTrivial F`) on these levels with values in `R`-modules
carrying an action of a monoid `Γ`. `towerAction F hF` is the colimit of `F`
over the levels, as a smooth representation of `G(A_f)` with the commuting
action of `Γ` (module
[HarrisTaylorCMSmallLevelGaloisTower](HarrisTaylorCMSmallLevelGaloisTower.md)).
There an element `g` acts as `op g⁻¹`, and a small level `U` corresponds to the
ordinary level `inverseOpposite U = {g | op g⁻¹ ∈ U}` of `G(A_f)`. The
hypothesis `TowerFixedVectorComparison F` says that for every level `U` the
colimit inclusion of `F(U)` is injective with image the vectors fixed by
`inverseOpposite U`.

## Results

- `exists_inverseOpposite_le`: if there is at least one small level, every
  open subgroup `J` of `G(A_f)` contains `inverseOpposite U` for some small
  level `U`. Proof: take any small level `U₀`. The normal core in `U₀` of the
  image of `J` in the opposite group (`CompactOpenLevel.normalCoreIn`) is a
  compact open level contained in `U₀`. It is therefore sufficiently small, and
  its ordinary level lies in `J`.
- `fixedVectors_le_of_le`: for `K ≤ J`, vectors fixed by `J` are fixed by `K`.
- `towerFixedLegEquiv`: under the fixed-vector comparison, the `R`-linear
  isomorphism from `F(U)` to the vectors of the tower fixed by
  `inverseOpposite U`. It is the underlying linear map of `towerFixedLegIso`,
  and sends `x` to its class in the colimit (`towerFixedLegEquiv_apply_coe`).
- `isAdmissible_towerAction`: under the fixed-vector comparison, with `R`
  noetherian, at least one small level and every `F(U)` a finite `R`-module,
  the representation of `G(A_f)` on the tower is admissible
  (`Langlands.IsAdmissible`). The tower is smooth by construction. For an open
  subgroup `J`, choose `U` with `inverseOpposite U ≤ J`. The `J`-fixed vectors
  form a submodule of the `inverseOpposite U`-fixed vectors, which are
  isomorphic to `F(U)` and hence finite. Over a noetherian ring a submodule of
  a finite module is finite.
- `hasContinuousOrbits_towerCompactOpenFixedVectors`: let `Γ` be the absolute
  Galois group of a field `k` and let the coefficients `L` be a topological
  field. Assume the fixed-vector comparison, at least one small level, and
  continuous Galois orbits at every level (`HasContinuousOrbits`, for the
  module topology of `L`). Then the Galois action on the vectors of the tower
  fixed by any compact open subgroup `J` of `G(A_f)` has continuous orbits.
  Proof: choose `U` with `inverseOpposite U ≤ J`. The inclusion `i` of the
  `J`-fixed vectors into the `inverseOpposite U`-fixed vectors is an injective
  linear map, so it has a linear left inverse `p`. Since `L` is a field, no
  finiteness is needed for this. The inclusion `i` commutes with the Galois
  action, and so does the isomorphism `e` from `F(U)` (`towerAction_ρ_ι_apply`).
  Hence the orbit of a `J`-fixed vector `x` is the image under the linear map
  `p ∘ e` of the orbit of `e⁻¹(i x)` in `F(U)`. That orbit is continuous by
  hypothesis, and every linear map is continuous for the module topologies.

## Mathematical origin

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*
(2001), III.2, pp. 96–97, deduce admissibility of the colimit of the
cohomology over levels from the identification of each level with the fixed
vectors of the colimit and the finite-dimensionality of each level. The
Galois continuity of the fixed vectors is reduced in the same way to the
continuity at each level. This module carries out these two steps for any
level-trivial tower over sufficiently small levels. It proves nothing about
cohomology: the fixed-vector comparison, the finiteness and the continuity at
each level are hypotheses.
