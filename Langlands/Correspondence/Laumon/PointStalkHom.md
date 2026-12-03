# The stalk cohomology as morphisms on the point

For `x : Spec F ⟶ Y` on a strict special fibre and `π : Spec F ⟶ Spec ℤ`,
write `P = Lx* C`. The cohomology used for a stalk is `Hⁿ(RΓ(Rπ_* P))`.
`pointSectionsHomEquiv` identifies it additively with morphisms from
`Lπ*(Λ[-n])` to `P`, where `Λ[-n]` denotes the degree-zero regular module
on `Spec ℤ` shifted by `-n`.

The construction first uses `rightDerivedCoyonedaSectionsAddEquiv` at
`Rπ_* P`, specialized to the regular module and its constant scalar action
`specZScalars`. The two adjunctions for shifts and for `Lπ* ⊣ Rπ_*` move
the shift to the source and pass to morphisms on the point. Naturality
gives `pointSectionsHomEquiv_map` for maps between direct images. Scalars
act by precomposition because the regular-module endomorphisms are central.
`specZScalars_central` uses the identification of every regular-module
endomorphism with multiplication by a section of the commutative ring object.

`pointStalkSemilinearTransport` is the composite from `Lτ* P` to `P` built using
the pullback square `x ≫ s_σ = Spec τ ≫ x` and the map on `C`.
`pointStalkAction_eq_transport` writes the stalk action using this composite and the
counit on `P`. Under `pointSectionsHomEquiv`, naturality and the counit
identity `map_homEquiv_comp_comp_counit_comp` reduce the action to the
formula `v ↦ c ≫ Lτ*(v) ≫ t`. Here `t` is `pointStalkSemilinearTransport` and `c`
is the pullback comparison along `Spec τ ≫ π = π`, evaluated at `Λ[-n]`.
