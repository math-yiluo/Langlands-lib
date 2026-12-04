# Coinvariants under finite-index transfer

Let `N` be a normal subgroup of finite index in `G`, and `τ` an irreducible
complex representation of `G` on `W`. Let `Γ₀` be a subgroup of finite index in
`Γ`, `ρ` an irreducible representation of `Γ` on `V`, and `T` a representation
of `N` on the same space `V`. Every element of `Γ₀` acts through `T`. A map
`g : Γ → G` is compatible: whenever `h' = g w * h * (g w)⁻¹`, the operators
satisfy `ρ w * T h = T h' * ρ w`. Let `f` be a nonzero intertwiner from `T` to
the restriction of `τ` to `N`.

`translateIntertwinerToProduct` collects the translates of `f` by the chosen
representatives of the cosets of `Γ₀`. This gives a map from `T` to a finite
product of copies of the restricted target.
`translateIntertwinerToProduct_injective`: its kernel is contained in the
common kernel of all translates. That kernel is invariant under the full
action of `Γ` and proper, hence zero because `ρ` is irreducible.

`subsingleton_coinvariants_of_transfer`: if the coinvariants of the restriction
of `τ` vanish at a subgroup `U` of `N`, so do the coinvariants of `T` at `U`.
The restriction of `τ` to `N` is semisimple by Clifford theory
(`FiniteIndexRestriction.isSemisimpleModule_asModule`), so the injection into
the finite product has an equivariant retraction. The finite product has zero
coinvariants at `U`, and applying coinvariants to the retraction gives the
same vanishing for `T`.
