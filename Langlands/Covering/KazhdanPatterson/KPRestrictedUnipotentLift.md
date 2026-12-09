# The lifted adelic upper unitriangular group as a restricted product of local lifts

The module `Langlands.Covering.KazhdanPatterson.KPRestrictedUnipotentLift` shows that on the adelic
cover of `GL_r(𝔸_K)` given by a restricted product cocycle `D` over the tame levels of a number
field `K`, the lift of the adelic upper unitriangular group `N(𝔸_K)` is the restricted product of
the canonical local lifts `kpLocalUpperUnipotentLift` of the groups `N(K_v)`. All declarations are in the namespace
`Langlands.KazhdanPatterson`; the coefficient group is killed by `n` (`hA`).

- `kpUpperUnipotentEval v` (module `KPUnipotentLocalFamily`) is the homomorphism
  `N(𝔸_K) → N(K_v)` taking the component at `v`.
- `eventually_kpUpperUnipotentEval_mem` (theorem): for `u ∈ N(𝔸_K)`, the component at almost
  every place lies in the tame level, because the entries of an adele are integral at almost
  every place.
- `kpLocalUpperUnipotentLift_mem_liftedLevel_of_mem` (theorem): the canonical local lift of a
  unipotent matrix in the tame level lies in the lifted level `D.liftedLevel v`: at a tame place
  by `kpLocalUpperUnipotentLift_mem_liftedLevel`, and at the other places because the tame level
  is trivial there.
- `kpRestrictedUpperUnipotentFamily D hA`: the homomorphism from `N(𝔸_K)` to the restricted
  product of the local covers taking `u` to the family of the canonical local lifts of its
  components; the previous two theorems put almost all of them in the lifted levels.
- `kpRestrictedUpperUnipotentLift D hA`: its composite with `D.coverMap`, a homomorphism from
  `N(𝔸_K)` to the adelic cover.
- `kpNumberFieldAdelicProjection_kpRestrictedUpperUnipotentLift` (theorem): it lifts the inclusion
  of `N(𝔸_K)` in `GL_r(𝔸_K)`.
- `isCompatibleBorelLift_kpRestrictedUpperUnipotentLift` (theorem): for every unipotent lift family
  `U` (`UnipotentLiftFamily`), the lift agrees with the block lifts of `U`
  (`IsCompatibleBorelLift`). Both restrict to homomorphic lifts of the groups of block unipotent
  matrices, which are `n`-divisible, through a projection whose kernel is central and killed by
  `n`; such lifts are unique.
- `UnipotentLiftFamily.lift_eq_coverMap_kpRestrictedUpperUnipotentFamily` (theorem): consequently
  every block lift `U.lift h X` is the image under `D.coverMap` of the family of the canonical
  local lifts of the components of the block unipotent matrix of `X`.
- `borelUnipotentLift_eq_coverMap_kpRestrictedUpperUnipotentFamily` (theorem): the column section
  `ñ(X) = borelUnipotentLift U X` of `N(𝔸_K)` is the image under `D.coverMap` of the family of the
  canonical local lifts of the components of `borelMatrixUpperUnipotent X` (`1 + X⁺`), by
  `borelUnipotentLift_eq_compatible`.
