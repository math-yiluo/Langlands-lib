# The coefficient universe lift preserves injective étale sheaves of modules

The module `Langlands.Geometry.EtaleCoefficientUniverseLiftInjective` proves that
the lift `sheafLift R X` of
[EtaleCoefficientUniverseLift](EtaleCoefficientUniverseLift.md) sends injective
étale sheaves of `R`-modules to injective sheaves of `ULift R`-modules. It is
internal and asserts no result from the literature. With exactness and full
faithfulness this lets Mathlib's
`Functor.mapExt_bijective_of_preservesInjectiveObjects` identify `Ext` groups
before and after the lift.

## Results

- `forget₂_preservesLimitsOfSize`: forgetting the `R`-module structure preserves
  limits indexed by categories in `Type u`. It is restriction of scalars along
  `ℤ → R` (a right adjoint) followed by the equivalence between `ℤ`-modules and
  abelian groups.
- `coinduce_preservesLimitsOfSize`: Mathlib's coinduction
  `ModuleCat.coinduce R : AddCommGrpCat ⥤ ModuleCat R` (homomorphisms
  `R ⟶ A` with `R` acting on the source) preserves such limits, being right
  adjoint to the forgetful functor (`ModuleCat.forget₂CoinduceAdj`).
- `coinduceLiftIso` and `coinduceLiftNatIso`: the coefficient lift of the
  coinduced module of `A` is the coinduced `ULift R`-module of `ULift A`,
  naturally in `A`. Elements are compared through Mathlib's
  `ModuleCat.coinduceObjAddEquiv`, which identifies a coinduced module with
  additive maps out of the ring.
- `sheafLiftCoinduceIso`: the same on étale sheaves. The lift of the coinduced
  sheaf of an abelian sheaf `J₀` is the coinduced sheaf of the universe lift of
  `J₀`.
- `injective_sheafLift_obj`: the lift of an injective sheaf `I` is injective.

## Proof of `injective_sheafLift_obj`

Let `F₀` be the underlying abelian sheaf of `I` and `F₀ ⟶ J₀` a monomorphism
into an injective abelian sheaf. Its transpose under weil-conjectures'
`Sheaf.forget₂CoinduceAdj` (forgetful functor left adjoint to coinduction on
sheaves) is a monomorphism `m : I ⟶ coinduce(J₀)`
(`Sheaf.mono_forget₂CoinduceAdj_homEquiv`). Since `I` is injective, `m` has a
retraction, so the lift of `I` is a retract of the lift of `coinduce(J₀)`. By
`sheafLiftCoinduceIso` the latter is `coinduce(ULift J₀)`. Here `ULift J₀` is
injective by weil-conjectures' `AlgebraicGeometry.Scheme.etale_ulift_injective`.
Coinduction preserves injectives, as the right adjoint of the exact forgetful
functor (`Adjunction.map_injective`, with
`Etale.preservesFiniteLimits_sheafForget₂`). A retract of an injective object is
injective (`Retract.injective`).
