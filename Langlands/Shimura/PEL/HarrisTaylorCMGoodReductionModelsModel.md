# Smooth proper models of a Harris CM level with extended torsion coefficients

## Main result

`cmHarrisGoodReductionModels` proves `CMHarrisGoodReductionModelsStatement`
for every small CM level `U` with the supplied representability `q` and
rigidity `hRigid`. It gives a finite set `S₀` of finite places of `ℚ` such
that for every `p ∉ S₀`, every place `v` of `F` above `p`, every finite place
`ℓ ≠ p` of `ℚ` and every torsion stage `r`, there is a smooth proper model
`f : 𝒳 ⟶ Spec O_(v)` with `j : S_U ⟶ 𝒳` identifying `S_U` with its generic
fibre. A finite locally constant étale sheaf `𝓜` of
`HarrisCoefficientIntegers K ℓ`-modules on `𝒳` is killed by a natural number
`N` whose image in `𝓞 F` lies outside `v`. The inverse image `j⁻¹ 𝓜` is
isomorphic to the `r`-th stage of Harris's coefficient system.

## Auxiliary results

* In `Langlands.Global`, `natCast_mem_asIdeal_iff_natGenerator_dvd` (a natural
  number lies in a finite place of `ℚ` iff the prime of the place divides
  it), `eq_of_prime_natCast_mem`, `eq_of_liesOver` (a finite place of a
  number field lies over at most one finite place of `ℚ`),
  `natCast_pow_not_mem_of_liesOver` (a power of the prime of `ℓ` lies in no
  place above `p ≠ ℓ`), `exists_finset_not_liesOver` (the places of `ℚ` below
  a finite family of finite sets of places of `K` form a finite set) and
  `isUnit_natCast_of_valuationSubringAtPrime` (an integer outside `v` is a
  unit on every scheme over `O_(v)`).
* `AdicSystem.powerReduction_nsmul_id_eq_zero` shows that if the image of
  `m : ℕ` belongs to `I`, then `m ^ n` kills the reduction of any module
  modulo `I ^ n`.
* `cmLevelRepresentation_finite_connectedComponents` shows that a represented CM level
  has finitely many connected components (it is proper, hence quasi-compact,
  and its connected components are open since it is locally Noetherian).
  `cmLevelRepresentation_component_smooth_proper` shows that each component is smooth
  and proper over `F` (the inclusion of a component is an open and closed
  immersion).
* For `exists_cmHarrisCoefficientTorsor_component_extension`, let `c` be a
  component of the level, `j` exhibit it as the generic fibre of a smooth
  scheme `𝒳` over `O_(v)` with `v` not containing any power of the prime of
  `ℓ`, and let the chosen representative abelian scheme on `c` be the base
  change along `j` of an abelian scheme `B` on `𝒳`. Then the restriction to `c`
  of Harris's coefficient torsor `cmHarrisCoefficientTorsor` (the torsor of the
  coefficient level cover, under the finite residual group
  `SmallCMResidualGroup`) is the pullback along `j` of a finite geometric
  torsor on `𝒳`. The lemma `exists_torsor_extension_of_smooth_trait` of
  `TraitModelTorsor` reduces this to the triviality of the kernel of
  `π₁(c) → π₁(𝒳)` on a geometric fibre. For `τ` in that kernel,
  `exists_fiber_fixed_of_model_kernel` of `HarrisTaylorCMModelKernelMonodromy`
  (with the unit hypothesis from `isUnit_natCast_of_valuationSubringAtPrime`)
  gives a fixed point of the coefficient level cover, and
  `torsorCover_pullback_smul_eq_of_smul_eq` of `TorsorExtension` shows that
  `τ` then fixes the whole fibre of the restricted torsor.

## Proof of the main result

`cmHarrisGoodReductionModels` applies
`cmHarrisGoodReductionModels_of_numberFieldAbelianModel` to
`Langlands.AbelianScheme.numberFieldAbelianModel`. This provides a smooth
proper model of each component over a ring of `S`-integers and an abelian
scheme on it recovering the representative abelian scheme on the generic
fibre. The reduction uses the geometry from `q` and the rigidity from
`hRigid`, so the supplied division and chart-index hypotheses need no
further application.

1. The level `S_U` is a finite coproduct of its connected components
   (`componentCoproductIsColimit`), each smooth and proper over `F`. By
   `exists_valuationSubringAtPrime_models` of `NumberFieldTraitModel` (which
   localizes the number-field model), each component `c` with its representative abelian scheme
   has, for `v` outside a finite set `S c` of places of `F`, a smooth proper
   model `𝒳 c` over `O_(v)` with generic fibre `c` carrying an abelian scheme
   `B c` whose base change is the representative.
2. `S₀` is the finite set of places of `ℚ` below some place in some `S c`
   (`exists_finset_not_liesOver`). For `p ∉ S₀` and `v` above `p`, all the
   models of step 1 exist. Since `ℓ ≠ p`, no power of the prime of `ℓ` lies in
   `v` (`natCast_pow_not_mem_of_liesOver`).
3. By `exists_cmHarrisCoefficientTorsor_component_extension`, the coefficient
   torsor at stage `r` restricted to each component extends to a finite
   geometric torsor `T c` on `𝒳 c`.
4. The model is `𝒳 = ∐ 𝒳 c` with `Sigma.desc f : 𝒳 ⟶ Spec O_(v)`, smooth and
   proper by the Library's `FiniteCoproduct.smooth_sigmaDesc` and
   `FiniteCoproduct.isProper_sigmaDesc`. The map `j = coproductModelMap` exhibits
   `S_U` as its generic fibre (`isPullback_coproductModelMap`).
5. The torsors glue to `sigmaTorsor T`, a finite geometric torsor on `𝒳`
   (`sigmaTorsor_isFiniteGeometricTorsor`), and `sigmaComparison` of
   `TorsorCoproduct` gives a morphism of torsors from the coefficient torsor
   on `S_U` to the pullback of `sigmaTorsor T` along `j`.
6. `𝓜` is the sheaf associated to `sigmaTorsor T` and the `r`-th stage `M` of
   Harris's coefficient diagram, which is finite
   (`cmHarrisCoefficientDiagram_finite`). It is finite locally constant
   (`etaleAssociated_isFiniteLocallyConstant`). The annihilator is
   `N = (prime of ℓ) ^ r`; it kills `M` (`powerReduction_nsmul_id_eq_zero`,
   since the prime lies in Harris's coefficient ideal), hence kills `𝓜`
   (`etaleAssociated_nsmul_id_eq_zero`), and `N ∉ v` by step 2.
7. Harris's coefficient system at stage `r` is, by definition
   (`cmHarrisCoefficientSystem_obj`), the sheaf associated to the coefficient
   torsor and `M`. The lemma `etaleAssociatedInverseImageIso` of
   `EtaleAssociatedExtension`, applied to the morphism of step 5, gives
   `j⁻¹ 𝓜 ≅` the `r`-th stage of the coefficient system.

## Origin

Kottwitz establishes good reduction and extension of the coefficient sheaf
for his level `S_K` in *On the λ-adic representations associated to some
simple Shimura varieties*, Invent. Math. 108 (1992), §5, printed p. 661
(`kottwitz-1992-lambda-adic-simple-shimura`). He uses the integral moduli
problem of *Points on some Shimura varieties over finite fields*, J. Amer.
Math. Soc. 5 (1992), §§5–6.

The proof here spreads out each component with its abelian scheme and
extends the coefficient torsor. A monodromy element in the kernel of the map
to the fundamental group of the model acts trivially on the Tate module at
the coefficient prime (`PrimeModelMonodromy`).
`fundamentalGroupMap_surjective_of_isOpenImmersion` in `OpenImmersionExtension`
gives surjectivity on fundamental groups from a nonempty open subscheme to
an irreducible locally Noetherian scheme with integrally closed domain
stalks. It uses the connected-cover argument of SGA 1, Exposé V, Proposition
8.2 (printed pp. 117–118 of the recomposed edition), which treats the
generic-point morphism of a connected normal locally Noetherian scheme.
The coefficient torsors descend along the resulting surjections and glue
over the finitely many components.
