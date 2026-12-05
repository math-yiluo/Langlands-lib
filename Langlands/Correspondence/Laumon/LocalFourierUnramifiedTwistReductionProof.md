# Proof of the reduction of the unramified-twist compatibility

Module `Langlands.Correspondence.Laumon.LocalFourierUnramifiedTwistReductionProof`.

`localFourierUnramifiedTwistReduction` proves `LocalFourierUnramifiedTwistReductionStatement`
(module `LocalFourierUnramifiedTwistReduction`) in every universe `u`: the base-line tensor
comparison `LocalFourierBaseLineTensorStatement` (module `LocalFourierBaseChange`) implies
`LocalFourierUnramifiedTwistStatement` (module `LocalFourierUnramifiedTwist`), the
compatibility of the local Fourier stalks with unramified twists (Henniart 1988, §4.3,
printed p. 510). The theorem is `localFourierUnramifiedTwist_of_baseLineTensor`, stated with the
premise as a hypothesis.

## Setting

Fix a finite field `k`, a prime `ℓ ≠ char k`, an additive character `ψ`, a phase `φ`, a
compatible system `S : LocalFourierSystem k`, an unramified character `χ` and an arithmetic
lisse sheaf `V` on the punctured origin trait `η`. Write `L` for the pullback to `η` of the
unramified line `unramifiedLine k ℓ χ` on `Spec k`, and `F_S(C)` for the degree-one local
Fourier stalk `localFourierStalk ℓ ψ φ C` of an input `C`, with the arithmetic action
`localFourierStalkAction ℓ ψ φ S C`.

The premise gives a compatible system `T` and, for the phase `φ`, a natural isomorphism `κ` of
local kernels, a trivialization `t` of the line on the strict chart, and for these a map

`e : stalk complex of Φ(K(V ⊗ᴸ L)) ⟶ stalk complex of Φ(K(V))`

at the closed pair, which is an isomorphism and whose map in degree one twists the actions of
`T` by `χ`: `IsChartUnramifiedTwist`, unfolded at the family `V ↦ K(localFourierInput ℓ V)`.
Here `K = localFourierKernel ℓ ψ φ`, `Φ` the vanishing cycles on the local Fourier chart, and
`V ⊗ᴸ L` the derived tensor product of `localFourierInput ℓ V` with the derived pullback of
`unramifiedLineComplex ℓ χ`. In degree one, the arithmetic actions in `IsChartUnramifiedTwist`
are, by definition, the actions `localFourierStalkAction ℓ ψ φ T` on the inputs
`V ⊗ᴸ L` and `V`.

## Proof

The isomorphism `τ` of the target is the composite

`F(localFourierInput ℓ (V ⊗ L)) ≅ F(V ⊗ᴸ L) ≅ F(localFourierInput ℓ V)`.

1. *Input comparison.* `localFourierInputTensorIso ℓ V (unramifiedLine k ℓ χ)` (module
   `LocalFourierInputTwist`) is an isomorphism `β` from the input of the lisse tensor product
   `fieldLisseTensor ℓ V L` to `V ⊗ᴸ L`. `localFourierStalkMapIso ℓ ψ φ T β` is the induced
   isomorphism of local Fourier stalks: `localFourierStalkMap` of a compatible system preserves
   identities and composition (`localFourierStalkMap_id`, `localFourierStalkMap_comp`, module
   `LocalFourierLisseLift`), so it carries isomorphisms to isomorphisms.
2. *The twist.* The second factor is the image under the degree-one homology functor of `e`,
   viewed as an isomorphism (`asIso`).
3. *Equivariance of the first factor.* `localFourierStalkAction_comp_stalkMap` (module
   `LocalFourierLisseLift`) shows that the stalk map of any morphism of inputs commutes with the
   arithmetic actions of a compatible system; it is applied to `T` and the morphism `β.hom`.
4. *Composite.* `IsTwistedIntertwining.comp_of_comm`: a map commuting with two endomorphisms,
   followed by a map that intertwines up to a scalar `r`, intertwines up to `r`. So `τ` twists
   the actions of `T` by `χ` (`localFourierUnramifiedTwist_of_stalkComplexIso`).
5. *Change of system.* `localFourierStalkAction_eq_of_systems ℓ ψ φ S T` (module
   `LocalFourierStalkCanonicity`) shows that the arithmetic actions of `S` and `T` on the local
   Fourier stalks are equal, on both inputs. Rewriting with it turns the twist relation for `T`
   into the one for `S` required by `LocalFourierUnramifiedTwistStatement`.

The degree used throughout is one, the degree of the local Fourier stalk. The premise is used
only for the given `k`, `ℓ`, `ψ`, `χ` and `φ`, and only through `T`, `κ`, `t` and the resulting
map `e`; its system of twists of vanishing cycles (`IsVanishingBaseLineSystem`) is not used.

## Auxiliary results

- `IsTwistedIntertwining.comp_of_comm`: composition of a commuting map and a twisted
  intertwiner.
- `localFourierStalkMapIso`: the isomorphism of local Fourier stalks induced by an isomorphism
  of inputs, built from `localFourierStalkMap_id` and `localFourierStalkMap_comp`.
