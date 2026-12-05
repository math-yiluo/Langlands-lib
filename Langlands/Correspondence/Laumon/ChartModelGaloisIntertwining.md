# Exchanges along chart endomorphisms intertwine the arithmetic actions

Let `t`, `s`, `e` be endomorphisms of a strict chart, of its special fibre and
of its geometric generic fibre that form an endomorphism of the nearby-cycles
model, with `t` an isomorphism. Let `σ`, `σ'` be arithmetic automorphisms,
acting by `g_σ`, `g_σ'` on the chart (`traitNearbyModelGalois`), by `s_σ`,
`s_σ'` on the special fibre and by `e_σ`, `e_σ'` on the geometric generic
fibre. Assume, with composition written in diagram order,

- `g_σ' ≫ t = t ≫ g_σ` on the chart (hypothesis `eT`),
- `s_σ' ≫ s = s ≫ s_σ` on the special fibre (hypothesis `eS`),
- `e_σ' ≫ e = e ≫ e_σ` on the geometric generic fibre (hypothesis `eG`).

Take the exchange of the cone triangles of specialization along
`t`, followed by the cone triangle of an identification
`c : Lt^* B^nr ≅ B''^nr`. This module shows that it intertwines the action of
`σ` on vanishing cycles at `B` with the action of `σ'` at `B''`. All
statements are generic in the trait map `ι` and the endomorphisms.

## Statements

- `leftDerivedUpperStarCompOfEq_inputCoherence`: take endomorphisms `gν`, `gσ`,
  `gσ'` of `T` over `g`, `id`, `id` along `π`, with `gσ' ≫ gν = gν ≫ gσ`. The
  two composites `L(gν ≫ gσ)^* Lπ^* B ⟶ Lπ^* Lg^* B` built from the composition
  isomorphisms of derived pullbacks agree. The proof combines the associativity
  laws `leftDerivedUpperStarCompOfEq_inv_app_assoc` and
  `leftDerivedUpperStarCompOfEq_hom_app_assoc` of the Library.
- `genExchange_intertwining` (on cone triangles): take automorphism data
  `ν`, `σ`, `σ'` of the squares of `genUnit`, with `gν`, `gσ`, `gσ'`
  isomorphisms, satisfying `gσ' ≫ gν = gν ≫ gσ`, `sσ' ≫ sν = sν ≫ sσ` and
  `eσ' ≫ eν = eν ≫ eσ`. Take maps
  `cσ`, `cν`, `cσ'` whose composites `L(gν ≫ gσ)^* P ⟶ P'` agree (`hc`). Then
  the exchange along `ν`, followed by the cone triangle of `cν`, intertwines
  `FunctorialCone.exchangeAct` of `σ` at `P` with that of `σ'` at `P'`.
  - Apply the composition law `genExchange_comp_hom₃` twice, to `σ` then `ν`
    and to `ν` then `σ'`. Both composites are the exchange along the same
    composite squares.
  - Naturality of `genExchange` moves the maps `cσ` and `cν` past the
    exchanges.
  - Hypothesis `hc` identifies the two remaining cone maps.
- `chartModel_transport_intertwining` (on vanishing cycles, for `t` an
  isomorphism, given the weak étaleness hypothesis
  `h : StrictTraitGenericPointsWeaklyEtaleStatement` of the chosen cone
  `chartSpecializationCone`): the relation transported to the chosen vanishing-cycles triangles, followed by the map of
  vanishing cycles of a morphism `κ : B'' ⟶ B'`. The actions of `σ` and `σ'`
  are the transported third components of `chartActTriangle`.
  - `genExchange_intertwining` applies to the squares of the model
    endomorphism and of `traitNearbyModelGalois`. The input coherence `hc` is
    stated as in `leftDerivedUpperStarCompOfEq_inputCoherence`.
  - Naturality of the arithmetic action (`chartAct_naturality`) moves `κ`.
  - The transport law
    `map_transportHom_comp_transportHom_comp_transportMap` of the cone
    `chartSpecializationCone` moves the relation to the chosen triangles.
- `chartModel_vanishing_intertwining` (same hypotheses): the same relation
  for maps `a`, `a'`,
  `T₃`, `m` equal to the transported actions, the transported third component
  and the transported map of `κ`. The equations are substituted, and the
  result follows from `chartModel_transport_intertwining` by the tactic
  `exact_opaque` (module `Langlands.Tactic.ExactOpaque`). The tactic keeps
  `leftDerivedUpperStarCompOfEq` opaque in the kernel's conversion check.

The module `Langlands.Correspondence.Laumon.TraitEndStalkTransport` applies
these results to the endomorphisms induced by an automorphism of the end trait,
such as the reflection `t ↦ −t` (Laumon (1987), printed p. 163).
