# Composition of exchanges of units between three adjunctions

Consider three adjunctions `j₀ ⊣ r₀`, `j₁ ⊣ r₁`, `j₂ ⊣ r₂`, functors
`t₂ : 𝒜₀ ⥤ 𝒜₁`, `t₁ : 𝒜₁ ⥤ 𝒜₂`, `t₃ : 𝒜₀ ⥤ 𝒜₂` between the sources and
`g₂`, `g₁`, `g₃` between the targets, with comparison squares
`c₂ : t₂ ⋙ j₁ ⟶ j₀ ⋙ g₂`, `c₁ : t₁ ⋙ j₂ ⟶ j₁ ⋙ g₁` and
`c₃ : t₃ ⋙ j₂ ⟶ j₀ ⋙ g₃`. Suppose `c₃` is the pasting of `c₂` and `c₁`
through transformations `ut : t₃ ⟶ t₂ ⋙ t₁` and `ug : g₃ ⟶ g₂ ⋙ g₁`.

`mateEquiv_app_paste₃` states that the mates (`mateEquiv`) of the three
squares paste in the same way, after `ut` and `ug`. The proof writes each
mate through the unit and counit (`mateEquiv_app_eq`) and moves the
transformations past the units and counits by naturality.

`unitExchangeSnd_paste₃` adds functors `iₙ : 𝒜ₙ ⥤ 𝒮ₙ`, comparisons
`a₂ : i₀ ⋙ s₂ ⟶ t₂ ⋙ i₁`, `a₁ : i₁ ⋙ s₁ ⟶ t₁ ⋙ i₂`,
`a₃ : i₀ ⋙ s₃ ⟶ t₃ ⋙ i₂`, and a transformation `us : s₃ ⟶ s₂ ⋙ s₁`.
The `c` squares are now isomorphisms. If the `a` squares paste through
`ut` and `us` and the `c` squares paste through `ut` and `ug`, then the
exchanges `unitExchangeSnd` of the targets `j ⋙ r ⋙ i` of the units
paste through `us`. This is the three-adjunction form of
`unitExchangeSnd_paste` from `Langlands.CategoryTheory.DerivedUnitConeExchange`,
where all three adjunctions are the same. The proof uses
`mateEquiv_app_paste₃`, the inverse form of the `c` pasting equation and
naturality of the mate of `c₁` and of `a₁`.
