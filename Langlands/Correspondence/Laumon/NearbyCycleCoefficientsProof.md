# Coefficient changes for nearby cycles on the strict charts: compatibilities, proof

Module `Langlands.Correspondence.Laumon.NearbyCycleCoefficientsProof`. The theorem
`Langlands.Henniart.Laumon.nearbyCyclesCoefficientNaturality` proves
`Langlands.Henniart.Laumon.NearbyCyclesCoefficientNaturalityStatement` (module
`Langlands.Correspondence.Laumon.NearbyCycleCoefficients`) at its universe parameter `u`.

## Notation

Let `a : Λ ⟶ Λ'` be a morphism of commutative condensed rings, `k` a field, and
`f : X ⟶ Spec A` a chart with `ι : A →+* endStrictRing k`. Let `M = traitNearbyModel ι f`, with
total space the strict chart `X^nr = strictChart ι f`, special fibre `i : X^nr_s ⟶ X^nr`
(`X^nr_s = strictChartSpecial ι f`), generic fibre `j` and `ε = j ≫ 𝟙`, and let
`p = strictChartProjection ι f : X^nr ⟶ X`. Write:

- `Ψ = Lε^* ⋙ Rj_* ⋙ Li^*` for `M.nearbyCycles Λ`, and `Ψ'` for `M.nearbyCycles Λ'`;
- `T` for the left derived extension of scalars `L(Mod.extendScalars (coefficientMap a Y))` on
  any scheme `Y`;
- `P_h = derivedUpperStarExtendScalarsIso a h : Lh^* ⋙ T ≅ T ⋙ Lh^*` for a morphism of schemes
  `h`, and `π_j = derivedUpperStarExtendScalarsPushHom a j : Rj_* ⋙ T ⟶ T ⋙ Rj_*`, the mate of
  `P_j.inv` along `Lj^* ⊣ Rj_*`;
- `cm K = chartNearbyCyclesCoefficientMap f a K : T(Ψ K) ⟶ Ψ'(T K)` for `K` on `X^nr`, which is
  by definition `(P_i)_{Rj_* Lε^* K} ≫ Li^*((π_j)_{Lε^* K}) ≫ Li^*(Rj_*((P_ε)_K))`;
- `B^nr = strictChartPullback Λ ι f B = Lp^* B` for `B` on `X`, so that
  `chartNearbyCycles Λ ι f B = Ψ(B^nr)`, and the comparison of the statement is
  `ncm B = nearbyCyclesCoefficientMap a f B = cm(B^nr) ≫ Ψ'((P_p)_B)`.

All four clauses of the statement are equalities of morphisms in derived categories of
pro-étale modules:

1. **Naturality.** For `g : B ⟶ B'`, `T(Ψ(Lp^* g)) ≫ ncm B' = ncm B ≫ Ψ'(Lp^*(T g))`.
2. **Specialization.** With `sp_B = nearbySpecialization Λ f B`,
   `T(sp_B) ≫ ncm B = (P_i)_{B^nr} ≫ Li^*((P_p)_B) ≫ sp'_{T B}`.
3. **Arithmetic action.** For `σ` in `Gal(endGenericClosure k/endField k)` with
   `(strictRingGalois σ).comp ι = ι`, `γ = strictChartSpecialGalois f σ hσ` and
   `act_B = nearbyCyclesAction Λ f B σ hσ`,
   `T(act_B) ≫ ncm B = (P_γ)_{Ψ(B^nr)} ≫ Lγ^*(ncm B) ≫ act'_{T B}`.
4. **Transitivity.** For `b : Λ' ⟶ Λ''` and `c : Λ ⟶ Λ''` with `a ≫ b = c`, and the
   transitivity isomorphisms `C_Y = coefficientChangeCompIso a b c hc Y : T_c ≅ T_a ⋙ T_b`,
   `ncm_c B ≫ Ψ''(Lp^*((C_X).hom_B)) = (C_{X^nr_s}).hom_{Ψ(B^nr)} ≫ T_b(ncm_a B) ≫ ncm_b(T_a B)`.

## Abstract lemmas

The section `Abstract` proves private lemmas about arbitrary categories, functors and natural
transformations; the theorems below instantiate them with the derived functors.

- `comparison_naturality_aux`: for a composite `ιi_{Rj Lε K} ≫ Li'(π_{Lε K}) ≫ Li'(Rj'(ιε_K))`
  built from isomorphisms `ιi : Li ⋙ TS ≅ TT₀ ⋙ Li'`, `ιε : Lε ⋙ TG ≅ TT ⋙ Lε'` and a
  transformation `π : Rj ⋙ TT₀ ⟶ TG ⋙ Rj'`, the family is natural in `K`. Proof: the naturality
  of `ιi.hom`, `π` and `ιε.hom`.
- `coefficientMap_naturality_aux`: if `cm` is natural, so is `cm(Lp B) ≫ Ψ'(P.hom_B)` for an
  isomorphism `P : Lp ⋙ TT ≅ TX ⋙ Lp'`. Proof: the naturality of `P.hom`.
- `comp_comp_aux`: pasting two commutative squares, `x ≫ y = u ≫ v` and `v ≫ z = w ≫ t` give
  `x ≫ y ≫ z = u ≫ w ≫ t`.
- `inv_aux`: from `f ≫ i.hom = T(e.hom) ≫ y ≫ z` for isomorphisms `e`, `i`, it follows that
  `T(e.inv) ≫ f = y ≫ z ≫ i.inv`.
- `pullbackExchange_aux`: transports a square for a family `Φ` to a family `cm` along
  `Φ K = cm K`.
- `galois_aux`: the abstract form of clause 3, described below.
- `comparison_comp_aux` and `comparison_comp_opaque_aux`: the abstract form of the transitivity
  of `cm`, described below.
- `coefficient_comp_aux`: passes from the transitivity of `cm` to that of `ncm`, described
  below.

The lemmas take the nearby-cycles functors as variables `Ψ` with a hypothesis
`Ψ = Lε ⋙ Rj ⋙ Li`, and the comparison maps as variables `cm` related to their composite
expressions by heterogeneous equalities; at the derived functors these hypotheses hold by
`rfl` and `HEq.rfl`.

## Clause 1

`chartNearbyCyclesCoefficientMap_naturality` is `comparison_naturality_aux` with `ιi = P_i`,
`π = π_j`, `ιε = P_ε`: `cm` is natural. `nearbyCyclesCoefficientMap_naturality` is
`coefficientMap_naturality_aux` with `P = P_p`.

## Clause 2

`nearbyCyclesCoefficientMap_nearbySpecialization` pastes (`comp_comp_aux`) two squares from the
module `Langlands.Correspondence.Laumon.NearbySpecializationProof`:

- `chartSpecialization_extendScalars f a (B^nr)`:
  `T(sp_{B^nr}) ≫ cm(B^nr) = (P_i)_{B^nr} ≫ sp'_{T B^nr}`;
- `chartSpecialization_naturality Λ' f ((P_p)_B)`: the naturality of specialization for `Λ'`
  at `(P_p)_B : T(Lp^* B) ⟶ Lp^*(T B)`.

Here `nearbySpecialization Λ f B` is by definition `chartSpecialization Λ f (B^nr)`.

## Clause 3

Let `Φ = traitNearbyModelGalois f σ hσ`, a morphism of models from `M` to itself over
`g = strictChartGalois f σ hσ` on the total space and `γ` on the special fibre, with pullback
exchange `α = Φ.pullbackExchange Λ : Ψ ⋙ Lγ^* ⟶ Lg^* ⋙ Ψ` and `α'` for `Λ'`. By definition
`act_B = α_{B^nr} ≫ Ψ(ce.inv_B)`, where `ce = leftDerivedUpperStarCompOfEq Λ e` for
`e = strictChartGalois_projection σ hσ : g ≫ p = p` is the isomorphism `Lp^* ≅ Lp^* ⋙ Lg^*`.

The abstract lemma `galois_aux` concludes clause 3 from four facts: the naturality of `cm`
(clause 1 on the chart), the naturality of `α'`, and the following two squares.

**The pullback exchange square** `hW`: for `K` on `X^nr`,

    T(α_K) ≫ cm(Lg^* K) ≫ Ψ'((P_g)_K) = (P_γ)_{Ψ K} ≫ Lγ^*(cm K) ≫ α'_{T K}.

This is the weil-conjectures theorem `NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app`
for `Φ`, stated there with weil-conjectures' comparison `M.extendScalarsComparison a`, which
`extendScalarsComparison_traitNearbyModel` identifies with `cm`: the definitions differ by
`Functor.map_comp` (one applies `Li^*` to a composite, the other to each factor), after which
the two sides agree by `rfl`. `pullbackExchange_aux` transports the square from one family to
the other.

**The coherence square** `hC`: for `B` on `X`,

    T(ce.inv_B) ≫ (P_p)_B = (P_g)_{Lp^* B} ≫ Lg^*((P_p)_B) ≫ ce'.inv_{T B}.

`derivedUpperStarExtendScalarsIso_hom_app_compOfEq` states, for any factorization
`h : g ≫ p = gp`, that `(P_gp)_M ≫ (compOfEq Λ' h).hom_{T M} = T((compOfEq Λ h).hom_M) ≫
(P_g)_{Lp^* M} ≫ Lg^*((P_p)_M)`; after `subst h` this is weil-conjectures'
`derivedUpperStarExtendScalarsIsoCompCoherence`. The factorization is kept variable so that the
equation `g ≫ p = p` of the strict charts can be substituted. Inverting the two composition
isomorphisms (`inv_aux`) gives `derivedUpperStarExtendScalarsIso_strictChartGalois_projection`,
which is the coherence square.

**Proof of `galois_aux`.** Expand `T(act_B) ≫ ncm B`, move `T(Ψ(ce.inv_B))` past `cm` by the
naturality of `cm`, replace `T(ce.inv_B) ≫ (P_p)_B` by the coherence square, apply the pullback
exchange square at `K = B^nr`, and move `α'` past `Lγ^*`-images by its naturality.

**Free variables for the pullback exchanges.** The weil-conjectures theorem is elaborated in a
context without some instances that the statement's module imports from weil-conjectures:
`coefficientMonoid` for the monoid structure of `condensedRingObj Λ Y` and
`compactInternalDerivedCategory` for the category structure of the derived categories. Its type
and the square `hW` written in this module are therefore the same expression except for these
instance arguments, which are definitionally equal. Comparing them with the concrete pullback
exchanges in place makes Lean unfold `Φ.pullbackExchange Λ` inside `(Φ.pullbackExchange Λ).app _`
instead of comparing the arguments, and the check does not finish within the heartbeat limit.

The proof therefore names the two pullback exchanges by free variables. The private theorem
`extendScalarsComparison_pullbackExchange_core` states `hW` for variables `α`, `α'` with
hypotheses `Φ.pullbackExchange Λ = α` and `Φ.pullbackExchange Λ' = α'`. Its proof takes the
weil-conjectures theorem for `Φ` as a hypothesis and replaces the two pullback exchanges in its
type by `α` and `α'` with the tactic `rewrite_syntactic` (module
`Langlands.Tactic.RewriteSyntactic`), which replaces syntactic occurrences and does not check
the motive in `MetaM`. The type obtained is closed by `exact`. The private theorem
`nearbyCyclesCoefficientMap_nearbyCyclesAction_core` states clause 3 for variables `act`, `act'`
with hypotheses `act = nearbyCyclesAction Λ f B σ hσ` and its analogue for `Λ'`. It introduces
`α` and `α'` by `obtain ⟨α, hα⟩ : ∃ α, Φ.pullbackExchange Λ = α := ⟨_, rfl⟩`, rewrites `act` and
`act'` as composites with `α`, `α'` (by `subst` and `rfl`), and applies `galois_aux`. The clause
theorem `nearbyCyclesCoefficientMap_nearbyCyclesAction` is the core theorem at `_ rfl _ rfl`.

## Clause 4

**Transitivity of `cm`.** `chartNearbyCyclesCoefficientMap_comp`: for `K` on `X^nr`,

    cm_c K ≫ Ψ''((C_{X^nr}).hom_K) = (C_{X^nr_s}).hom_{Ψ K} ≫ T_b(cm_a K) ≫ cm_b(T_a K).

It is `comparison_comp_opaque_aux`, which reduces to `comparison_comp_aux` by substituting the
definitions of the comparison maps. The hypotheses of `comparison_comp_aux` are the
composition laws of the comparisons along `i` and `ε` and of the push comparisons along `j`,
from the module `Langlands.Correspondence.Laumon.CoefficientChangePushHom`:

- `derivedUpperStarExtendScalarsIso_hom_app_coefficientChangeCompIso` (for `i` and for `ε`):
  `(P^c_h)_K = (C).hom ≫ T_b((P^a_h)_K) ≫ (P^b_h)_{T_a K} ≫ Lh^*((C).inv_K)`;
- `derivedUpperStarExtendScalarsPushHom_app_coefficientChangeCompIso` (for `j`):
  `(π^c_j)_E ≫ Rj_*((C).hom_E) = (C).hom_{Rj_* E} ≫ T_b((π^a_j)_E) ≫ (π^b_j)_{T_a E}`.

The proof of `comparison_comp_aux` substitutes the law for `ε` and the law for `i`, cancels the
inverse transitivity isomorphisms, applies `Li^*` of the push law at `Lε^* K`, and concludes by
the naturality of `π^b_j` at `(P^a_ε)_K` and of `P^b_i` at `(π^a_j)_{Lε^* K}` and at
`Rj_*((P^a_ε)_K)`.

**Transitivity of `ncm`.** `nearbyCyclesCoefficientMap_comp` is `coefficient_comp_aux` with
the composition law of the comparisons along `p`, the transitivity of `cm` at `B^nr` and the
naturality of `cm_b` (clause 1 for `b` on the chart) at `(P^a_p)_B`.

## Assembly

`nearbyCyclesCoefficientNaturality` introduces the data of the statement and gives the four
clauses by the clause theorems `nearbyCyclesCoefficientMap_naturality`,
`nearbyCyclesCoefficientMap_nearbySpecialization`,
`nearbyCyclesCoefficientMap_nearbyCyclesAction` and `nearbyCyclesCoefficientMap_comp`, as they
stand.

## Axioms

`#print axioms Langlands.Henniart.Laumon.nearbyCyclesCoefficientNaturality` lists only
`propext`, `Classical.choice` and `Quot.sound`.

## Imports

The module imports `Langlands.Correspondence.Laumon.CoefficientChangePushHom` (which imports
the statement's module), `Langlands.Correspondence.Laumon.NearbySpecializationProof` (for
`chartSpecialization_extendScalars` and `chartSpecialization_naturality`) and
`Langlands.Tactic.RewriteSyntactic`. Like the statement's module, it removes the instances
`CategoryTheory.sfbRegularAbMonoidal` and `CategoryTheory.sfbRegularAbSymmetric` and makes
`HasDerivedCategory.ofIsGrothendieckAbelian` a local instance.
