# Recognition of a reduction tower

The Library module `Langlands.Cohomology.DivisibleSystem.Reduction` defines
the reduction tower `reductionTower ℓ K` of a complex of modules `K`. Its
stage `i` is the cokernel of multiplication by `ℓ ^ i` (`powSMul ℓ i K`), with
projection `reductionπ ℓ K i`. This module recognizes the tower from any
compatible family of quotient maps that are degreewise reductions modulo
`ℓ ^ i`.

## Modules

`moduleReductionProjection_properties` considers a linear map `p : M → N` that
becomes the quotient map `L → L / ℓ^m L` under linear equivalences `M ≃ L` and
`N ≃ L / ℓ^m L`. It states that `p` is surjective, kills `ℓ^m • x`, and that
every element of its kernel is an `ℓ^m`-multiple.

## Complexes

Let `T : ℕᵒᵖ ⥤ HomologicalComplex (ModuleCat R) c` be a tower and
`π : const K ⟶ T` a natural family of maps with
`powSMul ℓ i K ≫ π.app i = 0` (`hzero`).

`isCokernel_of_degreewise_projection` states that `π.app i` is a cokernel of
`powSMul ℓ i K`, provided each `(π.app i).f j` is surjective and its kernel
consists of `ℓ ^ i`-multiples. The short complex
`K --ℓ^i--> K --π_i--> T_i` is exact degreewise, hence exact. Its second map
is an epimorphism, so it is a cokernel.

`reductionTowerProjectionIso` gives, when every `π.app i` is a cokernel of
`powSMul ℓ i K`, the natural isomorphism `reductionTower ℓ K ≅ T`. Each
component comes from uniqueness of colimits. Naturality is checked after the
epimorphism `reductionπ ℓ K i`, using `reductionπ_map` and naturality of `π`.
`reductionπ_comp_projectionIso` states that the isomorphism carries
`reductionπ ℓ K i` to `π.app i`.
