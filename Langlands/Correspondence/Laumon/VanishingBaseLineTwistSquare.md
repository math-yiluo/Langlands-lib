# The square of a twist of vanishing cycles by a trivialized base line

The module `Langlands.Correspondence.Laumon.VanishingBaseLineTwistSquare` proves the
complex-level square behind the unramified twist: for a twist `θ : Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W`
of vanishing cycles compatible with the trivializations of `W`, the map `Φ(B') ⟶ Φ(B)` induced by
an isomorphism `κ : B' ≅ B ⊗ W₀|_X` and a trivialization `t : W ≅ 𝟙` takes the arithmetic action
on `Φ(B')` to the action on `Φ(B)` followed by multiplication with the scalar
`specialBaseLineActionScalar` of `t`. Notation is that of
`Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`.

## General monoidal lemmas

Let `G` be a monoidal endofunctor of a monoidal category, with unit isomorphism `εIso G` and
tensor isomorphisms `μIso G`.

- `tensorHom_trivialization_eq`: for `A : G Φ ⟶ Φ`, `a : G V ⟶ V` and maps `τ : V ⟶ 𝟙`,
  `τ' : 𝟙 ⟶ V` with `τ ≫ τ' = 𝟙 V`,
  `(μIso G Φ V)⁻¹ ≫ (A ⊗ a) ≫ Φ ◁ τ ≫ ρ = G(Φ ◁ τ ≫ ρ) ≫ A ≫ ρ⁻¹ ≫ Φ ◁ r ≫ ρ` with
  `r = εIso.hom ≫ G τ' ≫ a ≫ τ`. Proof: `Functor.Monoidal.map_rightUnitor` writes `G ρ` through
  the comparison `δ` and `η`; naturality of `δ` and of the right unitor, the interchange law
  `whisker_exchange`, `η ≫ ε = 𝟙` and `τ ≫ τ' = 𝟙 V` reduce both sides to
  `δ ≫ (A ⊗ (a ≫ τ)) ≫ ρ`.
- `comp_trivialization_square`: if `G k₁ ≫ A₂ = A' ≫ k₁`, `G θ ≫ (μIso G Φ V)⁻¹ ≫ (A ⊗ a) =
  A₂ ≫ θ`, `h₂ = θ ≫ Φ ◁ τ ≫ ρ` and `m = k₁ ≫ h₂`, then
  `A' ≫ m = G m ≫ A ≫ ρ⁻¹ ≫ Φ ◁ r ≫ ρ`; it pastes the two squares with
  `tensorHom_trivialization_eq`.
- `map_comp_apply`: the value of `F (g ≫ h)` on an element, for a functor `F` to modules.

## The square

- `VanishingCyclesMaps.isIso_map`: a functorial system (`IsFunctorial`) sends isomorphisms to
  isomorphisms, with inverse the map of the inverse.
- `specialBaseLineTrivialization_hom_inv`: `(Li^* t ≫ ε⁻¹) ≫ (ε ≫ Li^* t⁻¹) = 𝟙`, the
  `hom_inv_id` of the isomorphism `Li^* W ≅ Li^* 𝟙 ≅ 𝟙`.
- `specialBaseLineActionScalar_eq`: the defining formula of `specialBaseLineActionScalar`.
- `act_comp_map_baseLineTrivialization_aux` and `act_comp_map_baseLineTrivialization`: for a
  functorial and equivariant system `S` (`IsFunctorial`, `IsEquivariant`), a twist `θ` of `B`
  satisfying `IsVanishingBaseLineTwist` and `IsVanishingBaseLineTrivialization`, `κ`, `t` and `σ`,
  ```
  S.act B' σ ≫ S.map(κ ≫ triv_t) = L(s_σ)^* S.map(κ ≫ triv_t) ≫ S.act B σ ≫ ρ⁻¹ ≫ Φ(B) ◁ r_σ ≫ ρ
  ```
  where `triv_t = strictBaseLineTrivialization f Λ W₀ B t` and `r_σ` is
  `specialBaseLineActionScalar f Λ W₀ t σ`. This is `comp_trivialization_square` for
  `G = L(s_σ)^*` with `k₁ = S.map κ` (equivariance of `S`, its naturality clause), `θ` (the action
  clause of `IsVanishingBaseLineTwist`), `h₂ = S.map triv_t` (`IsVanishingBaseLineTrivialization`),
  `τ = Li^* t ≫ ε⁻¹` and `m = S.map (κ ≫ triv_t)` (functoriality of `S`); the first form writes the
  scalar out and the second rewrites it as `specialBaseLineActionScalar`.
