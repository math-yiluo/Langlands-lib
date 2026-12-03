# Monodromy killed by a model fixes the coefficient level cover

Let `U` be a small CM level represented through `R U`, `c` a connected
component of its base with chosen geometric point `x̄` and chosen
representative abelian scheme `A_c` (as in
`HarrisTaylorCMSublevelFiberMonodromy`). Let `ρ` be an algebraic
representation of the unitary similitude group, `ℓ` a finite place of `ℚ`
with prime `p`, and `cmHarrisCoefficientLevel D ρ ℓ U m hm k ≤ U` Harris's
coefficient congruence level at `ℓ`, with forgetting map `π` to level `U`
(assumed finite étale).

## Main result

`exists_fiber_fixed_of_model_kernel`: let `b` be a morphism from the component
to a scheme `T` on which every power of `p` is a unit, let `B` be an abelian
scheme over `T`, and let `e : A_c ≅ b^* B`. If `σ ∈ π₁(component, x̄)` maps to
the identity of `π₁(T, x̄ ≫ b)`, then the image of `σ` in `π₁` of the level-`U`
base fixes some point of the geometric fibre of `π` over `x̄`.

## Proof

The representative's level structure is a `π₁`-fixed `U`-orbit of frames; pick
a frame `η` in it. Since the orbit is fixed, `σ • η = η · u` for some `u ∈ U`
(`RightOrbit.mk_mem_fixedPoints`, transported along the Library's scalar
extension equivalence of similitude groups and `hodgeLevelFunctor_obj_mem`).
By `rationalMonodromyRepresentation_eq_one_of_model` of
`PrimeModelMonodromy`, `σ` acts trivially on the rational `p`-adic Tate module
of `A_c`, because it is trivial on `π₁(T)` and `A_c` comes from `T`. By
`pointsMap_eq_one_of_primeTateMonodromyAt_eq_one` of
`HarrisTaylorCMPrimeMonodromyLevel`, the component of `u` at `ℓ` is the
identity, so `u` lies in the coefficient level
(`mem_cmHarrisCoefficientLevel_of_pointsMap_eq_one`). Hence `σ` fixes the
coefficient-level orbit of `η`, and `exists_fiber_fixed_of_sublevelOrbit_fixed`
of `HarrisTaylorCMSublevelFiberMonodromy` gives the fixed point of the fibre
of `π`.

## Origin

The fixed point transfers triviality of model-kernel monodromy on the
`p`-adic Tate module to the coefficient-level cover. For the coefficient
torsor over a smooth trait model, it supplies the fixed point used in the
extension argument of `HarrisTaylorCMGoodReductionModelsModel`. Compare the
extension of the coefficient sheaf over the smooth model in Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §5, printed p. 661
(`kottwitz-1992-lambda-adic-simple-shimura`).
