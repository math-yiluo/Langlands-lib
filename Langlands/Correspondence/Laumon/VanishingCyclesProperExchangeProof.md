# Proper exchange, pointed local restriction and coefficient compatibility of vanishing cycles

Module `Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeProof`. It proves
`Langlands.Henniart.Laumon.VanishingCyclesProperExchangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`):

    theorem vanishingCyclesProperExchange : VanishingCyclesProperExchangeStatement.{u}

The statement has four parts, for every commutative condensed ring `Λ` and field `k`; the page of
`Langlands.Correspondence.Laumon.VanishingCycles` states them in full (section "Statements") and
relates them to SGA 7 XIII.

1. Proper exchange: for a morphism of chart models `φ` over `a`, `a'` with `φ.total = a` and the
   special-fibre square `sq`, every complex `K` on the first strict chart has a morphism of
   triangles `θ` from the vanishing-cycles triangle of `Ra_* K` to `Ra'_*` of that of `K`, whose
   first component is the base change map of `sq` and whose second is the pushforward exchange of
   nearby cycles of `φ`, with third component invertible when the first two are.
2. Pointed local restriction: for a complex `B` on `X` and a geometric point `x` of the strict
   special fibre with separably closed field, a morphism from `Lx^*` of the vanishing-cycles
   triangle of `B^nr` to the triangle on `strictLocalSpecialization Λ f x B`, with first
   component `strictLocalStalkIso` and second `strictNearbyStalkRestriction Λ x B`, whose third
   component is invertible when the restriction is.
3. The base change map and the pushforward exchange commute with a change of coefficients
   `α : Λ ⟶ Λ'`, through the comparisons `ρ` of pushforward and extension of scalars and the
   coefficient comparisons of `Li^*` and `Ψ`.
4. For systems `S₁`, `S₂` of maps on vanishing cycles, every proper exchange `θ` with
   coefficients `Λ` at `K` gives one, `θ'`, with coefficients `Λ'` at `T_α K` whose third
   component corresponds to that of `θ` (`IsProperExchangeCoefficientCompatible`), when `ρ_a` at
   `K` and the coefficient comparison of nearby cycles at `Ra_* K` are invertible.

## Proof

The theorem collects four results proved in other modules:

- part 1: `exists_vanishingCyclesProperExchange` and `isIso_hom₃_of_vanishingCyclesProperExchange`
  (module `Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle`);
- part 2: `exists_pointedRestriction`
  (module `Langlands.Correspondence.Laumon.VanishingCyclesPointedRestriction`);
- part 3: `baseChangeMap_extendScalars` and `pushforwardExchange_extendScalars`
  (module `Langlands.Correspondence.Laumon.VanishingCyclesCoefficientExchange`);
- part 4: `exists_properExchange_extendScalars`
  (module `Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeCoefficients`).

Each result has the type of the corresponding clause except at proofs: the statement and the
other modules are elaborated in different contexts, and the proofs of instance arguments in them
have propositions that are equal only after unfolding (for example the category of abelian
groups written once as `Ab` and once as `AddCommGrpCat`). The tactic `exact_mod_proofs_reducible`
(module `Langlands.Tactic.ExactModProofsReducible`) closes each clause from the corresponding
result: it accepts two proofs whose propositions differ only at subterms that are equal with
reducible transparency, such as `Ab` and `AddCommGrpCat`, without unfolding the instances.
