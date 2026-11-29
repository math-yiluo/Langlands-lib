# Naturality of specialization on the strict charts: proof

Module `Langlands.Correspondence.Laumon.NearbySpecializationProof`. The theorem
`Langlands.Henniart.Laumon.nearbySpecializationNaturality` proves
`Langlands.Henniart.Laumon.NearbySpecializationNaturalityStatement` (module
`Langlands.Correspondence.Laumon.NearbySpecialization`) at its universe parameter `u`.

## The statement

Let `Λ` be a commutative condensed ring and `k` a field. For a chart `f : X ⟶ Spec A` with
`ι : A →+* endStrictRing k`, let `M = traitNearbyModel ι f`, with total space the strict chart
`X^nr = strictChart ι f`, special fibre `i`, generic fibre `j` and `ε = j ≫ 𝟙`. Its
nearby-cycles functor is `Ψ = Lε^* ⋙ Rj_* ⋙ Li^*`, and `chartSpecialization Λ f K : Li^* K ⟶ Ψ K`
is the specialization map of a complex `K` on `X^nr`. The statement is the conjunction of five
clauses, all equalities of morphisms in derived categories of pro-étale modules:

1. **Naturality.** For `g : K ⟶ K'`, `sp_K ≫ Ψ(g) = Li^*(g) ≫ sp_{K'}`.
2. **Tensor unit.** `M.unit Λ = (leftDerivedUpperStarUnitIso Λ M.i).inv ≫ sp_𝟙`.
3. **Exchange.** For a morphism of models `φ : M₁.Hom M₂ a a'` between the models of two charts
   with `φ.total = a`, and a commutative square `sq : CommSq M₁.i a' a M₂.i` of special fibres
   with comparison `ψ = pullbackSquareComparison Λ sq : Li₂^* ⋙ La'^* ≅ La^* ⋙ Li₁^*`:
   - (pullback) for `K` on the second chart,
     `La'^*(sp_K) ≫ (φ.pullbackExchange Λ)_K = ψ_K ≫ sp_{La^* K}`;
   - (pushforward) for `K` on the first chart,
     `sp_{Ra_* K} ≫ (φ.pushforwardExchange Λ)_K = μ_K ≫ Ra'_*(sp_K)`, where `μ` is the mate of
     `ψ.hom` along `La^* ⊣ Ra_*` and `La'^* ⊣ Ra'_*`.
4. **Arithmetic action.** For `B` on `X`, `σ` in `Gal(endGenericClosure k/endField k)` with
   `(strictRingGalois σ).comp ι = ι`, and `sp_B = nearbySpecialization Λ f B`: the pullback of
   `sp_B` along `strictChartSpecialGalois f σ hσ` followed by `nearbyCyclesAction Λ f B σ hσ`
   equals the comparison of the special square of `traitNearbyModelGalois f σ hσ` at the
   pullback `B^nr` of `B` to the strict chart, followed by `Li^*` of the inverse of
   `leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)` at `B`, followed by
   `sp_B`.
5. **Coefficients.** For a morphism `a : Λ ⟶ Λ'` of commutative condensed rings, with `T` the
   derived extension of scalars, `T(sp_K) ≫ chartNearbyCyclesCoefficientMap f a K =
   (derivedUpperStarExtendScalarsIso a M.i).hom_K ≫ sp'_{T K}`, where `sp'` is specialization
   with coefficients `Λ'`.

## The proof

### Specialization is the unit

`chartSpecialization_eq`: `chartSpecialization Λ f K = Li^*(η_K)`, where `η` is the unit of
`derivedUpperStarLowerStarAdjunction Λ M.j`, that is, of `Lj^* ⊣ Rj_*`. By definition
`chartSpecialization Λ f K` is `M.twistSpecializationMap Λ e`, which is
`Li^*(η_K ≫ Rj_*(e⁻¹))`, for the isomorphism `e : Lε^* K ≅ Lj^* K` composed of
`leftDerivedUpperStarCompOfEq` for `j ≫ 𝟙 = ε` and `Lj^*` of `leftDerivedUpperStarId`. The
weil-conjectures lemma
`leftDerivedUpperStarCompOfEq_hom_app_comp_map_leftDerivedUpperStarId_self` says that `e.hom` is
the identity, and `map_comp_map_inv_aux` concludes. The equality typechecks because on this
model `M.ε` and `M.j` are definitionally equal, so that `Ψ K` is `Li^* Rj_* Lj^* K`.

### Clauses 1 and 2

`chartSpecialization_naturality` rewrites both specialization maps by `chartSpecialization_eq`
and applies `Li^*` to the naturality of the unit (`map_unit_naturality_aux`).

`chartSpecialization_unit`: `M.unit Λ` is by definition
`(leftDerivedUpperStarUnitIso Λ M.i).inv ≫ Li^*(η_𝟙 ≫ Rj_*(u.hom ≫ u'.inv))` with `u` and `u'`
the unit isomorphisms `leftDerivedUpperStarUnitIso` along `j` and `ε`. On this model they are
the same isomorphism, so `u.hom ≫ u'.inv = 𝟙` (`map_comp_map_hom_inv_aux`), and what is left is
`chartSpecialization_eq`.

### Clause 3, pullback exchange

The lemma `pullbackExchange_aux` is about arbitrary categories. Given adjunctions `Lj₂ ⊣ Rj₂`
and `Lj₁ ⊣ Rj₁`, functors `Lt`, `Lg`, `Li₂`, `Li₁`, `La'`, isomorphisms
`ψ : Li₂ ⋙ La' ≅ Lt ⋙ Li₁` and `θ : Lt ⋙ Lj₁ ≅ Lj₂ ⋙ Lg`, put `Ψₙ = Ljₙ ⋙ Rjₙ ⋙ Liₙ`,
`σₙ = Liₙ(ηₙ)` and

    α = (Lj₂ ⋙ Rj₂) ◁ ψ.hom ≫ (Lj₂ ◁ mate(θ.hom) ≫ θ⁻¹ ▷ Rj₁) ▷ Li₁.

Then `La'(σ₂ K) ≫ α_K = ψ_K ≫ σ₁(Lt K)`. The proof uses the naturality of `ψ.hom` at the unit
`η₂`, Mathlib's `unit_mateEquiv`, which expresses the mate of `θ.hom` precomposed with `η₂`
through `η₁` and `θ.hom`, and `θ.hom ≫ θ.inv = 𝟙`.

In `chartSpecialization_pullbackExchange` this is applied with the derived pullbacks and direct
images of the two models, `θ = pullbackSquareComparison Λ ⟨φ.comm_j⟩`, and
`α = φ.pullbackExchange Λ`, whose definition in weil-conjectures is the displayed composite with
the comparisons of the squares `commSq_i`, `commSq_j`, `commSq_ε` of `φ`. Two points make the
definition match:

- The third factor of the definition uses the comparison of `commSq_ε`, not the inverse of the
  comparison of `commSq_j`. Since `ε = j` on both models and `φ.total = a`, the square
  `commSq_ε` is the transpose of `commSq_j`, and `pullbackSquareComparison_flip` identifies the
  comparison of the transpose with the inverse. The hypothesis `φ.total = a` of the statement is
  used here; the proof destructures `φ` and substitutes it.
- The first factor uses `commSq_i`, the statement an arbitrary proof `sq` of the same square.
  These are equal by proof irrelevance.

### Clause 3, pushforward exchange

The lemma `pushforwardExchange_aux` is again about arbitrary categories. Given adjunctions
`F ⊣ R`, `F' ⊣ R'`, transformations `α : Ψ₂ ⋙ F' ⟶ F ⋙ Ψ₁` and `β : I₂ ⋙ F' ⟶ F ⋙ I₁` with mates
`χ` and `μ`, and families `σ₂ : I₂ K ⟶ Ψ₂ K`, `σ₁ : I₁ E ⟶ Ψ₁ E` with `σ₁` natural and
`F'(σ₂ K) ≫ α_K = β_K ≫ σ₁(F K)` for all `K`, it concludes
`σ₂(R E) ≫ χ_E = μ_E ≫ R'(σ₁ E)`. Both sides are compared after transposition along `F' ⊣ R'`,
with Mathlib's `mateEquiv_counit` for `α` and for `β`.

`chartSpecialization_pushforwardExchange` applies it with `F = La^*`, `F' = La'^*`,
`α = φ.pullbackExchange Λ`, `β = ψ.hom`, the hypothesis being the pullback clause and the
naturality of `σ₁` being clause 1. `φ.pushforwardExchange Λ` is by definition the mate of
`φ.pullbackExchange Λ`.

### Clause 4

`nearbyCyclesAction Λ f B σ hσ` is by definition
`(Φ.pullbackExchange Λ)_{B^nr} ≫ Ψ(c)`, with `Φ = traitNearbyModelGalois f σ hσ`,
`B^nr = strictChartPullback Λ ι f B` and `c` the inverse of `leftDerivedUpperStarCompOfEq` at
`B`. `nearbySpecialization_nearbyCyclesAction` composes two squares (`comp_comp_aux`): the
pullback exchange square for `Φ` at `B^nr`, obtained from `pullbackExchange_aux` as above, and
the naturality square of clause 1 for `c`.

### Clause 5

The lemma `coefficient_aux`: in arbitrary categories, with adjunctions `Lj ⊣ Rj`, `Lj' ⊣ Rj'`,
functors `TT`, `TG`, `TS` and isomorphisms `ιi : Li ⋙ TS ≅ TT ⋙ Li'`, `ιj : Lj ⋙ TG ≅ TT ⋙ Lj'`,
let `π` be the mate of `ιj.inv` and

    c = ιi_{Rj Lj K} ≫ Li'(π_{Lj K}) ≫ Li'(Rj'(ιj_K)).

Then `TS(Li(η_K)) ≫ c = ιi_K ≫ Li'(η'_{TT K})`. The proof uses the naturality of `ιi.hom` at
`η_K`, `unit_mateEquiv` for `ιj.inv`, and `ιj.inv ≫ ιj.hom = 𝟙`.

`chartSpecialization_extendScalars` applies it with the three extension-of-scalars functors,
`ιi` and `ιj` the isomorphisms `derivedUpperStarExtendScalarsIso a` along `M.i` and `M.j`.
`chartNearbyCyclesCoefficientMap f a K` is by definition the composite `c`, with the comparison
along `M.ε` (which is the one along `M.j`) as last factor, and
`derivedUpperStarExtendScalarsPushHom a M.j` is by definition the mate `π`.

### How the lemmas are applied

The abstract lemmas take the nearby-cycles functors as variables `Ψ` with a hypothesis
`Ψ = Lj ⋙ Rj ⋙ Li`, and the transformations `α`, `σ`, `c` as variables related to their
composite expressions by heterogeneous equalities; all of these hypotheses are discharged by
`rfl` or by `chartSpecialization_eq`. The theorems with suffix `_core`
(`chartSpecialization_pushforwardExchange_core`, `nearbySpecialization_nearbyCyclesAction_core`,
`chartSpecialization_extendScalars_core`) state a clause with the exchange transformation, the
action, the comparison of the square or the coefficient comparisons replaced by variables `x`
under hypotheses `x = …`, and the clause theorem is the core theorem at `_ rfl`. In the proof of
`chartSpecialization_pullbackExchange` the same is done by `generalize`. This arrangement
concerns the cost of checking only: with the concrete terms in place, Lean unfolds the derived
functors and comparison isomorphisms when it matches the lemma against the clause. The
mathematics is that of the preceding sections.

### Assembly

`nearbySpecializationNaturality` introduces `Λ` and `k` and gives the five clauses. Clauses 1, 2
and 5 are given by their clause theorems as they stand. For the two parts of clause 3 and for clause 4, the
type of the clause theorem and the clause of the statement are the same expression except for
proofs nested in them: the unfolded statement carries the auxiliary theorems
`…_proof_k` that Lean generated when it elaborated the definitions involved, where the clause
theorems carry the proofs as elaborated in this module. The tactic `exact_mod_proofs` (module
`Langlands.Tactic.ExactModProofs`) closes the clause with the clause theorem through a cast
whose check compares only these proofs.

## Axioms

`#print axioms Langlands.Henniart.Laumon.nearbySpecializationNaturality` lists only `propext`,
`Classical.choice` and `Quot.sound`.

## Imports

The module imports `Langlands.Correspondence.Laumon.NearbySpecialization` (the statement) and
`Langlands.Tactic.ExactModProofs`. The weil-conjectures and Mathlib declarations it uses come
through the statement's imports. Like the statement's module, it removes the instances
`CategoryTheory.sfbRegularAbMonoidal` and `CategoryTheory.sfbRegularAbSymmetric` and makes
`HasDerivedCategory.ofIsGrothendieckAbelian` a local instance.
