# `Langlands.Endoscopy.Rigid.TorusRestrictionUnique`

For two families `ι`, `ι'` with the properties of `IsKalethaTorusFamily`
(`Langlands.Endoscopy.Rigid.TateNakayama`), the restrictions to `u` of representatives of
`ι(y)` and `ι'(y)` coincide (T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of
Math. 184 (2016), §4.2: the map (4.2) `Ȳ_{+,tor} → Hom(u, Z)^Γ` which `ι` is required to lift
is determined by `y`).

## Contents

- `IsLocalInvariant.charZero`: a field `F` with a local invariant in the sense of
  `IsLocalInvariant` (`Langlands.Endoscopy.Rigid.Gerbe`) has characteristic `0`: in the
  nonarchimedean case this is part of the hypothesis, and in the archimedean case `F` is
  isomorphic to `ℝ` or `ℂ`.
- `finite_pointSubgroup`: for a valid object `[Z → S]`, the group `Z(K)` is finite, since
  `Z` is finite over `F` (`PointTopology.finite_ringPoint_of_isFinite`) and `Z(K)` is the image
  of its `K`-points.
- `restrictCocycle_eq_of_isKalethaTorusFamily`: let `K` be a separable closure of `F`, `inv` a
  local invariant, `X = [Z → S]` a valid object and `y ∈ Ȳ_{+,tor}(X)`. If `a` and `b` are
  rigid cocycles with classes `ι(y)` and `ι'(y)`, then `a|_u = b|_u`.

## Proof of `restrictCocycle_eq_of_isKalethaTorusFamily`

`K` is separably closed of characteristic `0` (`IsLocalInvariant.charZero`). By
`exists_lift_level` (`Langlands.Endoscopy.Rigid.LiftLevel`) there are a representative `ȳ` of
`y` and a level `i` satisfying the hypotheses of the field `lifts`, which then gives
`CorrespondsAt q i ȳ (a|_u)` and `CorrespondsAt q i ȳ (b|_u)`. Both restrictions are
Galois-equivariant homomorphisms `u → S(K)` (`restrictCocycle_smul` and
`smul_mem_pointSubgroup` of `Langlands.Endoscopy.Rigid.Cohomology`; `Z(K)` is central since
`S` is commutative), and the kernel of `q` on `K`-points is the finite group `Z(K)` (the field
`ker` of `TorusObject.IsValid` and `finite_pointSubgroup`). So `correspondsAt_unique`
(`Langlands.Endoscopy.Rigid.CorrespondsUnique`) gives `a|_u = b|_u`.
