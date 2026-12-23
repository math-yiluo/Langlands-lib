# The local class map of a torus computed by the Tate–Nakayama cochain of a level

Let `F` be a nonarchimedean local field, `K` a separable closure, `T` a torus over `F`, and
`i` a level whose subgroup `N` fixes `Y = X_*(T_K)` pointwise, with field `E = K^N`
(module `Rigid/TorusTateNakayama/LevelField`), so that `T` splits over `E`. Let `c` be a
fundamental cocycle of `i` (`IsFundamentalCocycle (invariant F K) i c`). Kaletha's
Tate–Nakayama cochain (`tateNakayamaCochain`, Kaletha, *Rigid inner forms of real and p-adic
groups*, Ann. of Math. 184 (2016), §4.3 and the proof of Theorem 4.8) is

`(c ∪ λ)(σ) = ∏_{a ∈ Γ_{E/F}} ((σ a) λ)(c(σ, a)) ∈ T(K)`.

The main result, `Level.exists_torusClassMap`, says: there is an isomorphism
`d : H¹(Γ, T(K)) ≃ (Y_Γ)_tor` that is a local class map of `T` in the sense of
`LocalDuality.IsTorusClassMap` (it is normalized by the evaluation cup with every fixed
character), such that for every torsion class `ξ ∈ (Y_Γ)_tor` and every `λ ∈ Y` representing
it, the cochain `c ∪ λ` is a locally constant `1`-cocycle whose class is `d⁻¹(ξ)`.

## Contents

- `exists_torsionTransport`: an additive equivalence `f : M ≃ N` intertwining
  representations `ρ` of `G` and `τ` of `H` along a surjection `r : H → G` identifies the torsion
  coinvariants by some `q`, computed on representatives (`[y] = q ξ` implies `ξ = [f⁻¹ y]`), and
  every `τ`-fixed character `κ` pulls back to a `ρ`-fixed character with the same restriction
  to torsion coinvariants. (The private lemma `transportTorsion` of
  `LocalDuality/FiniteTorusProof.lean` proves the same without the representative clause; the
  proof is the same.)
- `Level.relativeExtend_normZeroCochain`: for `x ∈ X_*(T_E)` and `σ ∈ Γ`, inflation to `Γ`
  (`GaloisPoint.relativeExtend`) of the tensor evaluation of the normalized cochain
  `normZeroCochain A D a x` (`Cohomology/Tate/NormZeroCocycle.lean`, with `A = E^×`,
  `D = X_*(T_E)`, `a = Level.finiteCocycle i c`) at `σ|_E` equals `(c ∪ λ)(σ)` for the
  extension `λ` of `x` to `K`.
- `Level.exists_torusClassMap`, described above.

## Proofs

`Level.relativeExtend_normZeroCochain`. The normalized cochain is
`g ↦ ∑_{t ∈ Gal(E/F)} a(g, t) ⊗ (g t) x`. Inflation of a tensor evaluation of a sum is the
product of the evaluations over `K` of the images
(`Geometry.Building.Kottwitz.InducedCocharacterBasis.relativeExtend_coefficientEvaluation_sum`).
Reindex the product by `Level.quotEquiv : Γ_{E/F} ≃ Gal(E/F)`; at the class of `τ` the
coefficient is `c(σ, τ)` (`Level.finiteCochain_restrict`), and the cocharacter
`(σ|_E τ|_E) x` extended to `K` is `(σ τ') λ` for the chosen representative `τ'` of the class
of `τ` (`Weighted.ArithmeticComparison.extend_eq_tower`,
`cocharacterLattice.towerExtension_galois`, and `τ'|_E = τ|_E`). The tensor evaluation of
`u ⊗ μ` over `K` is `cocharacterEval μ u` by definition.

`Level.exists_torusClassMap` follows the proof of `LocalDuality.finiteTorusDuality`
(`LocalDuality/FiniteTorusProof.lean`) with the fundamental class of `E/F` represented by
`Level.finiteCocycle i c`:

1. The class of `a = Level.finiteCocycle i c` is a fundamental class
   (`Level.isFiniteFundamentalClass`), hence a Tate class (`GaloisCohomology.Local.localTateClass`).
2. `LocalDuality.finiteTensor` gives `e : (D_Γ)_tor ≃ H¹(Gal(E/F), E^× ⊗ D)` with
   `e[x]` the class of `normZeroCochain A D a x`; `LocalDuality.torusSplitting` gives
   `s : H¹(Gal(E/F), E^× ⊗ D) ≃ H¹(Γ, T(K))` computed by tensor evaluation and inflation;
   `exists_torsionTransport` along extension of cocharacters `D ≃ Y`
   (`cocharacterLattice.towerExtension_bijective`) gives `q : (D_Γ)_tor ≃ (Y_Γ)_tor`.
3. `d = (s ∘ e ∘ q⁻¹)⁻¹`. The exponential cup formula (`LocalDuality.exponentialCup`) shows that
   `d` computes `LocalDuality.HasTorusValueOver` over `E` for every fixed character, so `d` is a
   class map: the value of the evaluation cup does not depend on the splitting field
   (`LocalDuality.torusCupDescent` applied to the identity of `T`).
4. For `ξ = [λ]`: `q⁻¹ ξ = [x]` with `x = f⁻¹ λ` (`exists_torsionTransport`),
   `e[x]` is the class of `normZeroCochain A D a x`, and `s` of that class is the class of the
   cocycle `σ ↦ relativeExtend(evaluation(normZeroCochain A D a x (σ|_E)))`, which is `c ∪ λ`
   by `Level.relativeExtend_normZeroCochain`.

The proof of `Level.exists_torusClassMap` runs with `maxHeartbeats` raised to `1000000`.
