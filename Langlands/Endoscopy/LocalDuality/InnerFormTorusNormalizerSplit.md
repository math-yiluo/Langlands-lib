# The torus normalizer of an inner form from a stable maximal torus: proof

`Langlands.Endoscopy.LocalDuality.innerFormTorusNormalizerSplit` proves
`Langlands.Endoscopy.LocalDuality.InnerFormTorusNormalizerSplitStatement`:
`InnerFormStableTorusStatement` and `TorusPointsStructureStatement` imply
`InnerFormTorusNormalizerStatement`. The proof is group theory on `G(K)`; the
twisted action `σ ⋆ g = c(σ) σ(g) c(σ)⁻¹` is used as the homomorphism
`Langlands.Endoscopy.LocalDuality.InnerFormGalois.innerAct z c hz hc` from
`Gal(K/F)` to `MulAut G(K)`.

## Helper lemmas

In `Langlands.Endoscopy.LocalDuality.InnerFormTorusNormalizerSplit`, for a
homomorphism `act : Γ →* MulAut H` and a subgroup `A` of `H` stable under every
`act σ`:

* `act_mem_iff`: `act σ x ∈ A ↔ x ∈ A` (apply `act σ⁻¹`);
* `normalizer_stable`, `centralizer_stable`: the normalizer and the
  centralizer of `A` are stable under every `act σ`;
* `mem_normalizer_of_mem_centralizer`: the centralizer of `A` lies in its
  normalizer;
* `conj_mem_centralizer_inf`: the normalizer of `A` normalizes
  `centralizer A ⊓ B` for a normal subgroup `B`.

## The proof

Take `T` from `InnerFormStableTorusStatement` applied to `c`, the subgroup `G0`
and the structure of `T` (including `U`) from `TorusPointsStructureStatement`,
and put `N = Subgroup.normalizer (T : Set _)`,
`C = Subgroup.centralizer (T : Set _) ⊓ G0`.

* `N` and `C` are `⋆`-stable by the helper lemmas; for `C` also because `G0`
  is normal and Galois-stable.
* `C ≤ N`, `T ≤ C` (`T` is commutative and lies in `G0`), `U ≤ C`, `N`
  normalizes `C` and `T`, and `C` commutes with `T` hold by definition or by
  the helper lemmas.
* The decomposition `C = T · U`, `T ∩ U = 1`, the finiteness of `N ⧸ C`, the
  clauses on `U` and `T` and Hilbert 90 are clauses of the two hypotheses.
* Springer's lemma: for a locally constant cocycle `b` of `⋆`, the function
  `c'(σ) = b(σ) c(σ)` is locally constant with the same defect as `c`, because
  `b(στ) = b(σ) c(σ) σ(b(τ)) c(σ)⁻¹`. So `InnerFormStableTorusStatement`
  gives a maximal torus with points `T'` stable under
  `ψ_σ(y) = c'(σ) σ(y) c'(σ)⁻¹`, and conjugacy gives `g` with
  `x ∈ T' ↔ g x g⁻¹ ∈ T`. For `n = g b(σ) (σ ⋆ g)⁻¹` and `h = σ ⋆ u`, a direct
  computation gives `n h n⁻¹ = g ψ_σ(g⁻¹ u g) g⁻¹`, and
  `h ∈ T ↔ u ∈ T ↔ g⁻¹ u g ∈ T' ↔ ψ_σ(g⁻¹ u g) ∈ T' ↔ n h n⁻¹ ∈ T`. Hence `n`
  lies in `N`.
