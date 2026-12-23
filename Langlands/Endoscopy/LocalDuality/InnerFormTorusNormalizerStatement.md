# The torus normalizer of an inner form on `K`-points

`Langlands.Endoscopy.LocalDuality.InnerFormTorusNormalizerStatement : Prop`
collects the algebraic input of the proof of the theorem of Borel–Serre
(J.-P. Serre, *Galois cohomology*, Springer 1997, III §4.3, proof of
Theorem 4; V. Platonov and A. Rapinchuk, *Algebraic groups and number theory*,
proof of Theorem 6.14), in the setting of
`Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteStatement`. It is a derived
statement: its clauses are exactly what the group-theoretic argument of
`Langlands.GroupTheory.ContinuousH1.hasFiniteH1_of_torusNormalizer` uses,
written out for the twisted action, so that the field and algebraic-group
input of Serre's proof is one statement.

## Setting

* `F` is a field of characteristic `0` and `K` a separable closure of `F`
  (an algebraic closure, as `F` is perfect); `Γ = Gal(K/F) = K ≃ₐ[F] K` with
  the Krull topology. No local hypothesis on `F` is made: every clause holds
  over any field of characteristic `0`.
* `G` is an affine group scheme locally of finite type over `Spec F`
  (`IsAffineHom G.X.hom`, `LocallyOfFiniteType G.X.hom`), `z : Z ⟶ G` is
  central (`IsCentral z`), and `G(K) = G.affinePoints (CommAlgCat.of F K)` with
  the Galois action `σ • g`.
* `c : Γ → G(K)` is locally constant and its defect
  `c(στ)⁻¹ (c(σ) σ(c(τ)))` is the image of a `K`-point of `Z`. The twisted
  action `σ ⋆ g = c(σ) σ(g) c(σ)⁻¹` is the Galois action on the `K`-points of
  the inner form of `G` given by the image of `c` modulo `Z`.

## Conclusion

There are subgroups `N`, `C`, `T`, `U` of `G(K)` with:

1. `N`, `C` and `T` stable under `⋆`: `c(σ) σ(x) c(σ)⁻¹` lies in the subgroup
   whenever `x` does;
2. `C ≤ N`, `T ≤ C`, `U ≤ C`;
3. `n x n⁻¹ ∈ C` for `n ∈ N`, `x ∈ C`, and `n t n⁻¹ ∈ T` for `n ∈ N`,
   `t ∈ T`;
4. `x t = t x` for `x ∈ C`, `t ∈ T`;
5. every `x ∈ C` is `t v` with `t ∈ T`, `v ∈ U`, and `T ∩ U = 1`;
6. `N ⧸ C` (the quotient of `N` by `C` as a subgroup of `N`) is finite;
7. `U` is nilpotent and `v ↦ vⁿ` is a bijection of `U` for every natural
   number `n ≠ 0`;
8. `T` is divisible (`∀ n ≠ 0, ∀ t ∈ T, ∃ s ∈ T, sⁿ = t`) and
   `{t ∈ T | tⁿ = 1}` is finite for every `n ≠ 0`;
9. (Hilbert 90) there is an open subgroup `Δ₀ ≤ Γ` such that for every open
   subgroup `Δ ≤ Δ₀` and every locally constant `a : Γ → G(K)` with values in
   `T` and `a(δε) = a(δ) (δ ⋆ a(ε))` for `δ, ε ∈ Δ`, there is `t ∈ T` with
   `a(δ) = t⁻¹ (δ ⋆ t)` for all `δ ∈ Δ`;
10. (Springer) for every locally constant `b : Γ → G(K)` with
    `b(στ) = b(σ) (σ ⋆ b(τ))` there is `g ∈ G(K)` with
    `g b(σ) (σ ⋆ g)⁻¹ ∈ N` for all `σ`.

## Mathematical origin

By Cartier's theorem `G` is smooth. Let `G'` be the inner form, `T'` a maximal
`F`-torus of its identity component (Grothendieck), and take `T = T'(K)`,
`N` the normalizer of `T` in `G(K)`, `C` the centralizer of `T` in `G°(K)`
(the `K`-points of the Cartan subgroup `Z_{G°}(T')`) and `U` the unipotent
elements of `C`. Then:

* stability under `⋆` holds because `T'`, `G'°` and hence the normalizer and
  centralizer are defined over `F`;
* the Cartan subgroup is connected and nilpotent, hence the direct product of
  its maximal torus `T'` and its unipotent part (Borel, *Linear algebraic
  groups*, 10.6 and 11.7), which gives items 4, 5 and the nilpotency of `U`;
* `N ⧸ C` is finite because the Weyl group `N_{G°}(T') ⧸ Z_{G°}(T')` is finite
  (rigidity of tori) and `G ⧸ G°` is finite;
* unipotent groups in characteristic `0` have bijective power maps on points
  over an algebraically closed field (Milne, *Algebraic groups*, 15.2);
* `T(K) ≅ (Kˣ)^r` gives item 8;
* item 9 is Hilbert's Theorem 90 over `K^{Δ₀}` for `Δ₀` the fixing subgroup of
  a finite splitting field of `T'` over which the twisted action on `T` is the
  coordinatewise Galois action;
* item 10 is Springer's lemma (Serre, III §4.3, Lemma 6): the twist of `G'` by
  `b` has a maximal `F`-torus, whose `K`-points are `g⁻¹ T g` for some
  `g ∈ G°(K)` by conjugacy of maximal tori over `K`, and then
  `g b(σ) (σ ⋆ g)⁻¹` normalizes `T`.

The module states the proposition and does not prove it.
