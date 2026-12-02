# Restriction of a coinduced module: Mackey's decomposition

Module `Langlands.Correspondence.Laumon.CoinducedRestriction`, namespace
`Langlands.Henniart.Laumon` (auxiliary declarations in
`Langlands.Henniart.Laumon.CoinducedRestriction`).

For a group homomorphism `j : H →* G` and an action `N` of `H` on an abelian group,
`coinducedAction j N` (module `Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction`)
is the action of `G` by right translation, `(g • F)(x) = F(x g)`, on the functions `F : G → N`
with `F (j h * x) = h • F x`. This module restricts it along a homomorphism `ψ : Γ →* G` and
decomposes the restriction over the double cosets `ψ(Γ) \ G / j(H)`.

## Setting

The variables of the section `Bijection` are:

* `j : H →* G` injective (`hj`), `ψ : Γ →* G`, and `N : Action AddCommGrpCat.{v} H`;
* an index type `T`, groups `Γ' t`, and for each `t` an element `s t : G` and homomorphisms
  `ι t : Γ' t →* Γ`, `κ t : Γ' t →* H`;
* `hconj : ∀ t (a : Γ' t), ψ (ι t a) * s t = s t * j (κ t a)`;
* `hrange : ∀ t (γ : Γ), (s t)⁻¹ * ψ γ * s t ∈ j.range → γ ∈ (ι t).range`;
* `hdecomp : ∀ g : G, ∃! t : T, ∃ (γ : Γ) (h : H), g = ψ γ * s t * j h`.

So `s` is a system of representatives of the double cosets `ψ(Γ) g j(H)`, `ι t` maps onto the
preimage under `ψ` of `s_t j(H) s_t⁻¹`, and `κ t` is conjugation by `s_t⁻¹` on it. The `t`-th
summand is

```lean
abbrev Langlands.Henniart.Laumon.CoinducedRestriction.summand (t : T) :
    Action AddCommGrpCat.{max u₁ v} Γ :=
  coinducedAction (ι t) ((Action.res AddCommGrpCat.{v} (κ t)).obj N)
```

the module coinduced along `ι t` from `N` restricted along `κ t` (written `CoInd_t` below).

## Main results

```lean
def Langlands.Henniart.Laumon.CoinducedRestriction.restrictEquiv :
    (coinducedAction j N).V ≃ ∀ t, (summand ι κ N t).V

lemma Langlands.Henniart.Laumon.CoinducedRestriction.restrictEquiv_ρ (γ₀ : Γ)
    (F : (coinducedAction j N).V) (t : T) :
    restrictEquiv N hj hconj hrange hdecomp (((coinducedAction j N).ρ (ψ γ₀)).asHom.hom F) t =
      ((summand ι κ N t).ρ γ₀).asHom.hom (restrictEquiv N hj hconj hrange hdecomp F t)
```

**Mackey's decomposition**: the bijection `F ↦ (t ↦ (γ ↦ F (s_t⁻¹ ψ(γ))))` from `CoInd N` to
the product of the `CoInd_t`, carrying the action of `ψ γ₀` to the action of `γ₀` in each
component.

```lean
theorem Langlands.Henniart.Laumon.CoinducedRestriction.natCard_invariants [Fintype T]
    (S : Subgroup Γ) :
    Nat.card {F : (coinducedAction j N).V //
        ∀ g ∈ S, ((coinducedAction j N).ρ (ψ g)).asHom.hom F = F} =
      ∏ t, Nat.card {F : (summand ι κ N t).V //
        ∀ g ∈ S, ((summand ι κ N t).ρ g).asHom.hom F = F}

theorem Langlands.Henniart.Laumon.CoinducedRestriction.natCard_eq_prod [Fintype T] :
    Nat.card (coinducedAction j N).V = ∏ t, Nat.card (summand ι κ N t).V
```

For `T` finite and every subgroup `S` of `Γ`, `|CoInd(N)^{ψ(S)}| = Π_t |CoInd_t^S|`, and
`|CoInd N| = Π_t |CoInd_t|` (natural-number cardinalities, `0` for infinite types).

```lean
theorem Langlands.Henniart.Laumon.isDiscreteModule_coinducedAction_restrictScalarsHom
    (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E]
    (N : Action AddCommGrpCat.{v} (Ω ≃ₐ[E] Ω)) [Finite N.V] (hN : Action.IsDiscreteModule N) :
    Action.IsDiscreteModule
      (coinducedAction (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[K] Ω)) N)
```

For `Ω / K` Galois and `E / K` finite, the module coinduced along `Gal(Ω/E) ⊆ Gal(Ω/K)` from a
finite discrete module is discrete (the stabilizer of every vector is open for the Krull
topology).

```lean
theorem Langlands.Henniart.Laumon.cardinalSwan_coinducedAction_eq_sum
    {G : Type u} {H : Type w} [Group G] [Group H]
    {T : Type u₃} [Fintype T] (κ₀ : Type u₁) [Field κ₀] [Finite κ₀]
    {Γ' : T → Type u₂} [∀ t, Group (Γ' t)] {j : H →* G}
    {ψ : Gal(SeparableClosure (LaurentSeries κ₀)/LaurentSeries κ₀) →* G} {s : T → G}
    {ι : ∀ t, Γ' t →* Gal(SeparableClosure (LaurentSeries κ₀)/LaurentSeries κ₀)}
    {κ : ∀ t, Γ' t →* H} (N : Action AddCommGrpCat.{v} H) (hj : Function.Injective j)
    (hconj : ∀ t (a : Γ' t), ψ (ι t a) * s t = s t * j (κ t a))
    (hrange : ∀ t γ, (s t)⁻¹ * ψ γ * s t ∈ j.range → γ ∈ (ι t).range)
    (hdecomp : ∀ g : G, ∃! t : T, ∃ γ h, g = ψ γ * s t * j h)
    (hfin : ∀ t, Finite (summand ι κ N t).V)
    (hdisc : ∀ t, Action.IsDiscreteModule (summand ι κ N t)) :
    cardinalSwan (coinducedAction j N) κ₀ ψ =
      ∑ t, cardinalSwan (summand ι κ N t) κ₀ (MonoidHom.id _)
```

For finite `T`, finite `κ₀`, `Γ` the absolute Galois group of `κ₀((t))`, and finite discrete
summands, the cardinality Swan conductor (`cardinalSwan`, module
`Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction`) of `CoInd N` through `ψ`
is the sum of those of the `CoInd_t` through the identity.

## Proof

- `restrictFun` is the map `F ↦ (t ↦ (γ ↦ F (s_t⁻¹ ψ(γ))))`. Its components satisfy the
  coinduction condition along `ι t` by `inv_mul_conj`, a rearrangement of `hconj`:
  `s_t⁻¹ ψ(ι_t a γ) = j(κ_t a) s_t⁻¹ ψ(γ)`. `restrictFun_ρ` is the compatibility with the actions.
- Injectivity (`restrictFun_injective`): every `g` has `g⁻¹ = ψ γ s_t j h` by `hdecomp`, so
  `g = j(h⁻¹) s_t⁻¹ ψ(γ⁻¹)` and `F g = h⁻¹ • (restrictFun F t)(γ⁻¹)`.
- Surjectivity: `decompT`, `decompΓ`, `decompH` choose a decomposition `g = ψ γ s_t j h`, and
  `extendFun Φ g = h⁻¹ • Φ_t (γ⁻¹)` for the chosen decomposition of `g⁻¹`. `value_eq` shows that
  the value does not depend on the decomposition: two decompositions with the same `t` differ by
  `s_t⁻¹ ψ(γ₂⁻¹ γ₁) s_t = j(h₂ h₁⁻¹)`, so by `hrange` and `hj` there is `a` with
  `ι_t a = γ₂⁻¹ γ₁` and `κ_t a = h₂ h₁⁻¹`, and the coinduction condition of `Φ_t` matches the two
  values. Hence `extendFun_eq` (any decomposition may be used), `extendFun_mem` (the coinduction
  condition along `j`) and `restrictFun_extendFun`.
- `restrictEquiv` is `Equiv.ofBijective restrictFun`. For `natCard_invariants`, a function `F`
  is fixed by `ψ(S)` exactly when every component is fixed by `S` (`restrictEquiv_ρ` and
  injectivity). `Equiv.subtypePiEquivPi` with `Nat.card_pi` counts the product, and
  `natCard_eq_prod` is `Nat.card_pi` along `restrictEquiv`.
- `isDiscreteModule_coinducedAction_restrictScalarsHom`: `N` is fixed by `Gal(Ω/L)` for a finite
  extension `L` of `E` (`exists_fixingSubgroup_forall_ρ_eq`, module
  `Langlands.Correspondence.Laumon.TorsionCompletionSwanAdditivity`); take a finite Galois
  extension `M ⊇ L` of `K` (`Langlands.Ramification.Local.exists_finiteGalois_ge`). For
  `σ ∈ Gal(Ω/M)` and `γ ∈ Gal(Ω/K)`, `γ σ γ⁻¹` fixes `M`, hence comes from some `a ∈ Gal(Ω/E)`
  fixing `L`, and `F(γ σ) = F(a γ) = a • F γ = F γ`. So the open subgroup `Gal(Ω/M)` fixes every
  coinduced function.
- `cardinalSwan_coinducedAction_eq_sum`: each summand's integrand is integrable
  (`integrableOn_swanIntegrand`, module
  `Langlands.Correspondence.Laumon.TorsionCompletionSwanAdditivity`, with base `e`), so the
  integral of the sum is the sum of the integrals (`integral_finsetSum`). Pointwise in `t > 0`,
  `natCard_invariants` (with `S` the upper ramification group `G^t`) and `natCard_eq_prod`
  turn the logarithm of the quotient of cardinalities into the logarithm of a product of
  positive quotients, which `Real.log_prod` splits.

The lemmas `ρ_mul_apply'` and `ρ_one_apply'` are the action of a product and of the identity,
elementwise.

## Sources

Mackey's formula for the restriction of an induced representation: Serre, *Linear
Representations of Finite Groups*, GTM 42, Springer, 1977 (`serre-1977-linear-representations`),
§7.3, Proposition 22, printed p. 58: `Res_K Ind_H^G W = ⊕_{s ∈ K\G/H} Ind_{H_s}^K (W^s)` with
`H_s = K ∩ s H s⁻¹`. The module uses coinduced functions on abelian groups and allows an
arbitrary homomorphism `ψ : Γ →* G`. The group `Γ' t` maps onto `ψ⁻¹(s_t j(H) s_t⁻¹)`, the
subgroup corresponding to `H_s`, and `κ t` supplies the action after conjugation. The
additivity of the conductor for a finite family comes from multiplying the cardinalities of
the fixed groups. This is the cardinality form of the additivity of the Swan conductor,
which is linear in the character by the positive-index part of the conductor sum in Serre,
*Local Fields* (`serre-1979-local-fields`), VI §2, Proposition 2 and its first corollary,
printed pp. 99–100.
