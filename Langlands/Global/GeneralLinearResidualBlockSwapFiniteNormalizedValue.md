# Shahidi's operator at a finite place against the normalized numerator

At a finite place `v` of the number field `F`, this module compares Shahidi's intertwining operator, used in the joint factorization of the block-swap integral (module `CuspidalPairEisensteinJointFactorization`), with the numerator of a normalized presentation. The operator there is taken on the completion `F_v` with its own topology, while the normalization identities hold for the canonical topology of the p-adic field `padicField v`. The two topologies are equal (`CompletionPadic.completion_topology_eq`) but not definitionally. The module therefore works with the underlying representations `P₀`, `P₁` (objects of `Rep`) and proofs of their smoothness for the canonical topology. It never identifies smooth representations bundled over the two topologies. The canonical bundled representation of `P` with smoothness proof `h` is written as the literal structure `⟨P, h⟩`.

## Definition

- `padicNormalizedValue v P₀ P₁ h₀ h₁ Q s g f`: for representations `P₀`, `P₁` of `GL_{r+1}(F_v)`, `GL_{t+1}(F_v)` with proofs `h₀`, `h₁` of smoothness for the canonical topology, a rational family `Q` for the blocks `(⟨P₀, h₀⟩, ⟨P₁, h₁⟩)`, a parameter `s`, a point `g` and a source section `f`, the normalized value `repNormalizedValue` (module `ShahidiNormalizedTopology`), as a vector of `P₁ ⊗ P₀`.

## Results

- `exists_padicBlockSwap_normalized`: let `Q` be a normalized presentation of the interchange of the blocks `(⟨P₀, h₀⟩, ⟨P₁, h₁⟩)` with witnesses `L`, `e` for `ψ_v` and the self-dual measure `ν`, with central characters `ω`. Let `μ` be a Haar measure on the `(t+1) × (r+1)` matrices over the completion, heterogeneously equal to `rectangularMeasure ν (t+1) (r+1)`. Then there is `a` such that for `Re s > a`, every section `f` in the convergence domain of `μ` and every `g`,

  `(normalizingDenominator(b s) · Q.denAt (b s)) • pairFlip⁻¹ ((Shahidi's operator for μ applied to f)(g)) = (c · normalizingNumerator(b s)) • pairFlip⁻¹ (padicNormalizedValue v P₀ P₁ h₀ h₁ Q s g f)`,

  with `c = (ω₀(−1)^{t+1})⁻¹`. Shahidi's operator is the one of the joint factorization: it uses the modulus scaling law of `μ` and the proofs `h₀`, `h₁`.
- `exists_localFactor_blockSwap_normalized`: the case `P₀ = (D.localFactor v).obj`, `P₁ = (Dd.localFactor v).obj` for spectral presentations `D`, `Dd` with carriers in the field universe. Shahidi's operator is written for `(D.localFactor v).representation` and `(Dd.localFactor v).representation`, as in the joint factorization `blockSwapArchimedeanIntegral_eq_sum`.

## Proofs

The measurable structure of the completion is the Borel structure of the completion topology. By `CompletionPadic.completion_topology_eq` it equals the canonical Borel structure. With this equation and the bundled representations `⟨P₀, h₀⟩`, `⟨P₁, h₁⟩`, `exists_shahidiTargetEval_eq_repNormalizedValue` gives the identity before `pairFlip⁻¹`. Applying the linear equivalence `pairFlip⁻¹` to both sides gives the claim. The corollary is the instantiation.
