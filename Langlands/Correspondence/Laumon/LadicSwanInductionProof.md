# Proof of the ℓ-adic Swan induction formula

Module `Langlands.Correspondence.Laumon.LadicSwanInductionProof`.

The theorem

```lean
theorem Langlands.Henniart.Laumon.ladicSwanInduction :
    LadicSwanInductionStatement.{uK, uΩ, uV}
```

proves `Langlands.Henniart.Laumon.LadicSwanInductionStatement` of
`Langlands.Correspondence.Laumon.LadicSwanInduction`, in its universes `uK`, `uΩ`, `uV` and with
no hypothesis beyond those of the statement. For a nonarchimedean local field `K` of
characteristic `p`, a separable closure `Ω`, an intermediate field `E` finite over `K` with
realization `S`, ramification index `e` and residue degree `f`, it gives `δ : ℕ` with
`differentIdeal 𝒪[K] S.Integers = maximalIdeal S.Integers ^ δ` and, for every prime `ℓ`
invertible in the residue field of `K` and every continuous ℓ-adic representation `A` of
`Gal(Ω/E)` with a finite model,

`ladicSwan id (Ind A) = f (ladicSwan id A + (δ + 1 − e) dim A)`,

where `Ind A = FiniteRepresentation.induceAlong (AlgEquiv.restrictScalarsHom K) _ A`. The
theorem depends on `propext`, `Classical.choice` and `Quot.sound` only.

## Route

Serre (*Local Fields*, VI §2, Proposition 4 and its corollary) proves the Artin conductor
formula `a_K(Ind ρ) = f (a_E(ρ) + δ dim ρ)` for representations `ρ` of the subgroup `Gal(L/E)` of
a finite Galois group `Gal(L/K)`, with `fδ` the valuation of the discriminant of `E/K`; removing
the tame terms gives the Swan formula `sw_K(Ind ρ) = f (sw_E(ρ) + (δ + 1 − e) dim ρ)`. The
Library has both formulas as `Langlands.Ramification.Local.positiveCharFiniteConductorInduction`,
for finite-dimensional representations over coefficient fields of characteristic different
from `p`. An ℓ-adic
representation of `Gal(Ω/E)` need not factor through a finite quotient: its inertia may act with
infinite image. Only wild inertia acts through a finite quotient (Laumon 1987, (2.1.2.2)), and
Laumon's Swan conductor only involves wild inertia. The proof therefore carries out Serre's
fixed-space computation on the wild inertia groups at a finite level, and reads the arithmetic
of the extension `E/K` off the finite-level theorem applied to the trivial representation.

1. **A finite level.** Since `ℓ` is invertible in the residue field of `K`, it is invertible in
   that of `E` (the residue field map `𝓀[K] → 𝓀[E]` is injective). `wildImageFinite` (module
   `Langlands.Correspondence.Laumon.WildImageFiniteProof`), applied over `E` to `A`, gives a
   finite Galois level of `Ω/E` through which the wild inertia `P_E` of `E` acts, and
   `exists_finiteGalois_ge` a finite Galois level `M` of `Ω/K` containing `E` and this level.
   Write `G_j` for the lower groups of `M/K` (realization `localTopologicalData K M`), `H_j` for
   those of `M/E` (realization `localTopologicalData E (extendFiniteGalois h)`), `N` for an index
   with `G_N = 1` (`exists_lowerRamificationGroup_eq_bot`), and `P_j`, `P'_j` for the
   finite-level subgroups `finiteLevelLowerGroup` of the wild inertia of `K` and of `E` at `M`.
   Then `H_N = 1` (`comap_levelRestriction_lowerRamificationGroup`).
2. **The different exponent.** `SwanInduction.level_arithmetic` at the level `galoisClosure E`
   gives `δ`; at the level `M` it gives `δ_M` with the same different, and `δ_M = δ` because the
   powers of the maximal ideal of the discrete valuation ring `S.Integers` are pairwise distinct
   (`SwanInduction.pow_maximalIdeal_injective`, from `Ideal.pow_right_strictAnti`).
3. **Fixed vectors of `Ind A`.** By `FiniteRepresentation.finrank_fixedVectors_induceAlong`
   (module `Langlands.WeilDeligne.InductionAlongFixedVectors`) and
   `comap_restrictScalarsHom_finiteLevelLowerGroup` (module
   `Langlands.Correspondence.Laumon.WildInertiaSubextension`, `P_j ∩ Gal(Ω/E) = P'_j`),
   `dim (Ind A)^{P_j} = [Gal(Ω/K) : Gal(Ω/E) P_j] · dim A^{P'_j}`, and `dim Ind A = [E : K] dim A`
   (`rank_induceAlong`, `index_range_restrictScalarsHom_intermediateField`).
4. **Wild inertia of `K` acts on `Ind A` through `Gal(M/K)`.** `P_N` lies in the kernel of the
   restriction to `M`, hence in `Gal(Ω/E)` (`SwanInduction.ker_absoluteFiniteRestriction_le_range`),
   and `P'_N` acts trivially on `A`; so `dim (Ind A)^{P_N} = [E : K] dim A = dim Ind A`, and every
   element of wild inertia restricting trivially to `M` lies in `P_N` and acts trivially.
5. **Both conductors at the finite level.** `ladicSwan_eq_sum_finiteLevelLowerGroup` (module
   `Langlands.Correspondence.Laumon.LadicSwanFiniteLevelSum`) gives
   `sw_K(Ind A) = Σ_{1 ≤ j < N} (|G_j| / |G_0|) (dim Ind A − dim (Ind A)^{P_j})` and
   `sw_E(A) = Σ_{1 ≤ j < N} (|H_j| / |H_0|) (dim A − dim A^{P'_j})`.
6. **Indices.** For `j ≥ 1`, restriction to `M` is surjective with kernel inside `Gal(Ω/E)`, and
   carries `Gal(Ω/E)` onto the image `H` of `levelRestriction h`
   (`SwanInduction.map_range_restrictScalarsHom`) and `P_j` onto `G_j`
   (`map_finiteLevelLowerGroup`). So `[Gal(Ω/K) : Gal(Ω/E) P_j] = [Gal(M/K) : H G_j]`
   (`SwanInduction.index_sup_eq_index_map_sup`), and
   `[Gal(M/K) : H G_j] |G_j| = [E : K] |H_j|` (`SwanInduction.index_sup_mul_lowerGroupOrder`,
   from `SwanInduction.index_sup_mul_card` and `H_j = levelRestriction⁻¹ (G_j)`).
7. **Assembly.** With these, each summand of `sw_K(Ind A)` is
   `[E : K] (|G_j| − |H_j|) / |G_0| · dim A + f (|H_j| / |H_0|) (dim A − dim A^{P'_j})`
   (`SwanInduction.term_identity`, using `[E : K] |H_0| = f |G_0|`), and
   `Σ_{1 ≤ j < N} [E : K] (|G_j| − |H_j|) / |G_0| = f (δ + 1 − e)`. Summing gives the formula.

## The arithmetic of the level (`SwanInduction.level_arithmetic`)

For a finite Galois level `M ⊇ E` of `Ω/K`, the theorem gives `δ` with
`differentIdeal 𝒪[K] S.Integers = maximalIdeal S.Integers ^ δ`,
`Σ_{1 ≤ j < N} [E : K] (|G_j| − |H_j|) / |G_0| = f (δ + 1 − e)` for every `N` with `G_N = 1`, and
`[E : K] |H_0| = f |G_0|`, in `ℚ`. Its proof:

- `SwanInduction.levelAlgebra` makes `M` an `E`-algebra through the inclusion `E ⊆ M`, with
  `IsScalarTower K E M` (`levelAlgebra_isScalarTower`). `positiveCharFiniteConductorInduction`
  applied to `K → E → M`, `S` and `T = localTopologicalData K M` gives `δ` and the Artin and Swan
  formulas for every finite-dimensional representation of `M ≃ₐ[E] M` over a coefficient field
  of characteristic different from `p`. They are applied to the trivial representation of
  `M ≃ₐ[E] M` on `ℚ`, whose characteristic `0` differs from `p` (`ringChar ℚ = 0`, discharged
  explicitly in the proof).
- In `Gal(M/K)` the image of `M ≃ₐ[E] M` under restriction of scalars is the image `H` of
  `levelRestriction h` (`SwanInduction.range_restrictScalarsHom_levelAlgebra`, through the
  `E`-algebra identification `SwanInduction.levelEquiv` of `M` with `extendFiniteGalois h`), and
  `[Gal(M/K) : H] = [E : K]` (`SwanInduction.index_range_levelRestriction`).
- The conductors are finite sums: `SwanInduction.swanConductor_eq_sum_Ico` writes
  `swanConductor T F ρ` as `Σ_{1 ≤ j < N} (|G_j| / |G_0|) (dim ρ − dim ρ^{G_j})` when `G_N = 1`,
  from `Ramification.swanConductor_eq_sum_range`, and
  `SwanInduction.artinConductor_eq_tame_add_swanConductor` adds the term
  `dim ρ − dim ρ^{G_0}` (`Ramification.artinConductor_eq_tame_add_swan`). For the trivial
  representation every fixed space is everything, so its conductors over `E` vanish, and
  `InducedFixedVectors.finrank_fixedVectors_coind` gives `dim (Ind 1)^{G_j} = [Gal(M/K) : H G_j]`
  and `dim Ind 1 = [Gal(M/K) : H]`.
- The Swan formula then reads
  `Σ_{1 ≤ j < N} (|G_j| / |G_0|) ([E : K] − [Gal(M/K) : H G_j]) = f (δ + 1 − e)`, which with
  `[Gal(M/K) : H G_j] |G_j| = [E : K] |H_j|` is the first identity. The Artin formula gives
  `[E : K] − [Gal(M/K) : H G_0] + f (δ + 1 − e) = f δ`; with `[E : K] = e f`
  (`localRamificationFactor_mul_residueDegree`) this is `[Gal(M/K) : H G_0] = f`, and the case
  `j = 0` of the index identity gives `[E : K] |H_0| = f |G_0|`.

This lemma is compiled with `set_option maxHeartbeats 800000`: matching the Artin formula of
the finite-level theorem against `artinConductor_eq_tame_add_swanConductor` for the coinduced
trivial representation exceeds the default limit.

## Other auxiliary results (namespace `Langlands.Henniart.Laumon.SwanInduction`)

- `index_sup_mul_card`: for an injective `φ : J →* G` into a finite group and a normal subgroup
  `N`, `[G : φ(J) N] · |N| = [G : φ(J)] · |φ⁻¹ N|`.
- `index_sup_eq_index_map_sup`: for a surjective `f : G →* Q` with kernel inside `X`,
  `[G : X ⊔ Y] = [Q : f(X) ⊔ f(Y)]`.
- `conductorTerm_eq`: the `i`-th Artin summand of a finite extension is
  `(|G_i| / |G_0|) (dim V − dim V^{G_i})`.
- `le_of_forall_algebraMap_mem`, `ker_absoluteFiniteRestriction_le_range`: `E ⊆ M`, and the
  automorphisms of `Ω` fixing `M` fix `E`.
- `comap_levelRestriction_lowerRamificationGroup`: `H_i` is the preimage of `G_i` under
  `levelRestriction h` (`levelRestriction_mem_lowerRamificationGroup_iff`).
- `term_identity`: if `c a = n b` and `n h₀ = f g₀` with `g₀, h₀ ≠ 0`, then
  `(a / g₀)(n D − c d) = n (a − b) / g₀ · D + f (b / h₀)(D − d)`.

## Sources

- J.-P. Serre, *Local Fields*, GTM 67, Springer, 1979 (`serre-1979-local-fields`): VI §2,
  Proposition 4 and its Corollary, pp. 101–102 (the induction formula for the Artin conductor),
  VI §2, Proposition 2 and Corollary 1', pp. 100–101 (the Artin conductor as the weighted sum
  over `j ≥ 0` of codimensions of fixed spaces; removing the term `j = 0` gives the Swan
  conductor), IV §1, Proposition 2, p. 62 (`H_i = G_i ∩ H`). The derivation of the Swan form
  `f (sw_E + (δ + 1 − e) dim)` from Serre's Artin formula is explained on the page of the
  statement, `LadicSwanInduction.md`.
- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987) (`laumon-1987-fourier-weil`), (2.1.2.2)–(2.1.2.5), p. 152:
  wild inertia acts through a finite quotient and `s(V) = Σ_λ λ dim V_λ`.

## Imports

`Langlands.Correspondence.Laumon.LadicSwanInduction` (the statement),
`Langlands.Correspondence.Laumon.WildInertiaSubextension`,
`Langlands.Correspondence.Laumon.WildImageFiniteProof`,
`Langlands.WeilDeligne.InductionAlongFixedVectors`,
`Langlands.LocalFactor.Ramification.LocalConductorInductionProof`,
`Langlands.LocalFactor.Ramification.Herbrand.LocalQuotientProof` (for
`QuotientBridge.integerAction_faithful`) and
`Langlands.GaloisCohomology.Local.Arithmetic.Extension` (the residue field algebra and the
continuity of `K → E`).
