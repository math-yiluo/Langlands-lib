# Normalizing scalars as products of rank-one factors

Module `Langlands.Endoscopy.GenericIntertwining.RootFactorProduct`, importing
`Langlands.Endoscopy.GenericIntertwining.LeviChambers`.

## Definitions

Let `std : ι → Parabolic G` be a family of standard parabolic decompositions and `M` a
subgroup. The module `LeviChambers` defines the root Levi subgroups of `M`
(`IsRootLevi std M L`: `L` is a Levi subgroup containing `M`, different from `M`, and
minimal with these properties) and the chamber distance `chamberDistance std M Q Q'`, the
number of root Levi subgroups `L` with `Q.P ⊓ L ≠ Q'.P ⊓ L`.

- `separatingLevis std M Q Q'` is the set of these `L`:
  `{L | IsRootLevi std M L ∧ Q.P ⊓ L ≠ Q'.P ⊓ L}`. By definition,
  `chamberDistance std M Q Q'` is its `Set.ncard`.
- For a function `f : Subgroup G → Subgroup G → Subgroup G → ℂ`,
  `rootFactorProduct std M f Q Q'` is the finite product (`finprod`)
  `∏ᶠ L ∈ separatingLevis std M Q Q', f L (Q.P ⊓ L) (Q'.P ⊓ L)`.
  It is `1` when the separating set is infinite (the `finprod` convention); on the
  classical models `M` has finitely many root Levi subgroups.

The intended reading is `f L H H' = r^L_{H'|H}`, the normalizing factor of the Levi
subgroup `L` for its two parabolics `H, H'` with Levi factor `M`, and
`rootFactorProduct std M f Q Q' = r_{Q'|Q}` (the Library's convention `r Q Q' = r_{Q'|Q}`,
as in `ScalarAdditiveOn`).

## Origin

Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups* (2013), §2.3, defines for `P, P' ∈ P(M)` the normalizing factor (2.3.3)

`r_{P'|P}(φ_λ) = L(0, ρ^∨_{P'|P} ∘ φ_λ) δ(ρ^∨_{P'|P} ∘ φ_λ, ψ_F)⁻¹ L(1, ρ^∨_{P'|P} ∘ φ_λ)⁻¹`,

where `ρ_{P'|P}` is the adjoint representation of `ᴸM` on `n̂_{P'} / (n̂_{P'} ∩ n̂_P)` and
`δ(φ, ψ_F) = ε(0, φ, ψ_F) ε(1/2, φ, ψ_F)⁻¹` ((2.3.1)). The space
`n̂_{P'} / (n̂_{P'} ∩ n̂_P)` is the direct sum, over the root hyperplanes of `a_M` separating
the chambers of `P` and `P'`, of the corresponding spaces for the Levi subgroup `L` of the
hyperplane and its parabolics `P ∩ L`, `P' ∩ L`. `L`-functions and `δ`-factors are
multiplicative in direct sums, so `r_{P'|P}` is the product of the rank-one factors
`r^L_{P'∩L|P∩L}`. This module records that product shape abstractly. It does not
define the rank-one factors.
