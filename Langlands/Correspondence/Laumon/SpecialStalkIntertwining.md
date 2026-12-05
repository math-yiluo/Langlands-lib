# Intertwining of stalk actions by transports of stalks

Let `C` be a complex on the strict special fibre of a chart over the end trait,
with maps `act σ : L(s_σ)^* C ⟶ C` along the endomorphisms
`s_σ = strictChartSpecialGalois f σ hσ` given by Galois elements `σ`.
`pointStalkAction` (module `Langlands.Correspondence.Laumon.NearbyCycleContinuity`)
is the induced action of `σ` on the stalk complex at a point `x` with
`x ≫ s_σ = Spec τ ≫ x`.

- `pointStalkAction_eq_specialStalkTransport`: the stalk action of `σ` at `x`
  is the transport of stalks `specialStalkTransport` along `s_σ`, the map
  `act σ` and the endomorphism `Spec τ` of the point. Both sides are rewritten
  to the same explicit formula. The right side uses `specialStalkTransport_eq`.
  The left side unfolds `pointStalkAction` and `pointStalkComplex`, inlines its
  `let`s and is matched with `stalkTransport_eq_aux` by
  `exact_mod_proofs_lenient`.
- `specialStalkTransport_intertwining`: let `M : Ls^* C ⟶ C'`,
  `a : L(s_σ)^* C ⟶ C` and `a' : L(s_σ')^* C' ⟶ C'` with
  `s_σ' ≫ s = s ≫ s_σ`. Assume the two composites

      L(s ≫ s_σ)^* C ≅ Ls^* L(s_σ)^* C ⟶ Ls^* C ⟶ C'
      L(s ≫ s_σ)^* C = L(s_σ' ≫ s)^* C ≅ L(s_σ')^* Ls^* C ⟶ L(s_σ')^* C' ⟶ C'

  agree. Take a point `x` with `x ≫ s = e ≫ x`, `x ≫ s_σ = e_σ ≫ x`,
  `x ≫ s_σ' = e_σ' ≫ x` and `e_σ' ≫ e = e ≫ e_σ`. Then the transport along `M`
  intertwines the transports along `a` and `a'`. The composition law
  `specialStalkTransport_comp` (module
  `Langlands.Correspondence.Laumon.SpecialStalkTransportLaws`) turns both sides
  into transports along `s ≫ s_σ`. Their maps are the two composites, which
  agree by hypothesis.
- `pointStalkAction_intertwining`: the same statement for the stalk actions
  `pointStalkAction` of `σ` on `C` and of `σ'` on `C'`. Here the point is a
  morphism `x : Spec F → X_s` to the strict special fibre, for a commutative
  ring `F`, and its domain endomorphisms are `Spec τ`, `Spec τ_σ` and
  `Spec τ_σ'` for ring endomorphisms `τ`, `τ_σ`, `τ_σ'` of `F`. Assume the
  square `s_σ' ≫ s = s ≫ s_σ` (`eS`) and the agreement of the two composites
  above (`hM`), and

      x ≫ s = Spec τ ≫ x,   x ≫ s_σ = Spec τ_σ ≫ x,   x ≫ s_σ' = Spec τ_σ' ≫ x,
      Spec τ_σ' ≫ Spec τ = Spec τ ≫ Spec τ_σ.

  Write `T` for the transport `specialStalkTransport` along `s` and `M` at `x`
  with domain endomorphism `Spec τ`. Then, in diagram order,

      pointStalkAction(σ) ≫ T = T ≫ pointStalkAction(σ'),

  where the left action is that of `σ` on the stalk of `C` at `x` through
  `τ_σ`, and the right one is that of `σ'` on the stalk of `C'` through
  `τ_σ'`. It follows from the two previous results.

These are the intertwining relations required in `IsChartTraitTransport`
(module `Langlands.Correspondence.Laumon.LocalFourierBaseChange`). That
predicate, with the transport `specialStalkTransport`, is the Library's
construction of the transport of vanishing-cycles stalks for the compatibility
of the local Fourier transforms with simultaneous negation of both coordinates.
