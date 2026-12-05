# Proof: complex conjugation preserves cohomological automorphic finite parts

Module `Langlands.Shimura.Unitary.CohomologicalFinitePartConjugationProof`.

`Langlands.Shimura.CentralSimpleUnitaryData.cohomologicalFinitePartConjugation` proves the
proposition `D.CohomologicalFinitePartConjugationStatement C` of the module
`Langlands.Shimura.Unitary.CohomologicalFinitePartConjugationStatement`, for every central simple
unitary datum `D` and every family `C` of Harris signature charts. Unfolded, the proposition says:
for every field `L` with `Algebra ℚ L`, every embedding `j : L →+* ℂ`, every representation `πf`
of `GG(𝔸_f)` on an `L`-vector space `V`, every algebraic representation `ρ` of `GG ×_ℚ L` on
`W` and every `i : ℕ`,

```lean
D.IsCohomologicalAutomorphicFinitePart C j πf ρ i →
  D.IsCohomologicalAutomorphicFinitePart C ((starRingEnd ℂ).comp j) πf ρ i
```

The theorem has exactly this type and adds no hypotheses. Its proof uses only the standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

Mathematically, the occurrence of `π_∞ ⊗ πf` in the automorphic forms through `j` is carried by
complex conjugation to an occurrence of `π̄_∞ ⊗ πf` through `c ∘ j`. Complex conjugation also
carries the relative Lie algebra cohomology of `π_∞ ⊗ ξ_j` to that of `π̄_∞ ⊗ ξ_{c∘j}`.

The motivation comes from Clozel (*Représentations galoisiennes associées aux représentations
automorphes autoduales de `GL(n)`*, Publ. Math. IHÉS 73 (1991), §5.2). There he chooses one
field `L ⊂ ℂ` over which both the finite part and the coefficients are defined, establishes the
cohomological occurrence through that embedding, and compares local Satake parameters. Clozel
does not state the transport from `j` to `c ∘ j`; it is a derived input. The Library needs it
because its comparison of Clozel's frame polynomials with a unitarizable spectrum
(`roots_map_clozelFrameEmbedding` in `Langlands.Shimura.Unitary.ClozelFrameSpectrumOrientation`)
is stated for the conjugate embedding `clozelFrameEmbedding j = c ∘ j`.

The Lean proof assembles results of three helper modules:

- `Langlands.Representation.Archimedean.GKModuleConjugation`: conjugate `(𝔤, K)`-modules and the
  conjugation of relative cohomology;
- `Langlands.Shimura.Unitary.SimilitudeComplexConjugation`: conjugation of `𝔤_ℂ` and of
  automorphic forms;
- `Langlands.Shimura.Unitary.SimilitudeCoefficientConjugation`: conjugation of the coefficient
  systems `ℂ ⊗_{L, j} -`.

## Conjugating an embedding of a tensor product

This file first proves four generic lemmas, in the namespace `Langlands.Archimedean`. Let `V`,
`X`, `X'` and `F` be complex vector spaces, with conjugate-linear bijections `γ : X → X'` and
`Λ : F → F`. Write `Γ = TensorProduct.congr (ConjSpace.equiv V) γ : V ⊗ X → V̄ ⊗ X'`, a
conjugate-linear bijection.

- `conjTensorMap γ Λ Ψ = Λ ∘ Ψ ∘ Γ⁻¹ : V̄ ⊗ X' →ₗ[ℂ] F`, for a linear map `Ψ : V ⊗ X → F`. It is
  complex linear because it composes two conjugate-linear maps with a linear map.
  `conjTensorMap_congr` gives `conjTensorMap γ Λ Ψ (Γ m) = Λ (Ψ m)`.
- `injective_conjTensorMap`: if `Ψ` is injective, so is `conjTensorMap γ Λ Ψ`.
- `conjTensorMap_comp_rTensor`: suppose `Ψ ∘ (a ⊗ 1) = b ∘ Ψ`, `a' (conj v) = conj (a v)` on
  `V̄`, and `Λ b = b' Λ`. Then `conjTensorMap γ Λ Ψ ∘ (a' ⊗ 1) = b' ∘ conjTensorMap γ Λ Ψ`.
- `conjTensorMap_comp_lTensor`: suppose `Ψ ∘ (1 ⊗ g) = b ∘ Ψ`, `γ g = g' γ`, and `Λ b = b' Λ`.
  Then `conjTensorMap γ Λ Ψ ∘ (1 ⊗ g') = b' ∘ conjTensorMap γ Λ Ψ`.

For the last two, every element of `V̄ ⊗ X'` has the form `Γ m`. The proof first shows
`(a' ⊗ 1) (Γ m) = Γ ((a ⊗ 1) m)`, respectively `(1 ⊗ g') (Γ m) = Γ ((1 ⊗ g) m)`, on pure tensors.
It then rewrites with `conjTensorMap_congr` and the hypotheses.

## The main proof

Assume `D.IsCohomologicalAutomorphicFinitePart C j πf ρ i`. This provides the following data
for `j`:

- a `(𝔤, K_∞)`-module `(ρ_∞, π_∞)` on `V_∞`, which is irreducible;
- an injective linear map `Ψ : V_∞ ⊗ (ℂ ⊗_{L,j} V) → 𝒜(GG)` satisfying the three intertwining
  conditions;
- nontrivial cohomology `H^i(𝔤, K_∞; π_∞ ⊗ ξ_j)`.

Let `σ = D.complexLieConj`. By `isConjugation_archimedeanPair`, `σ` is a conjugation of the pair
data `D.archimedeanPair C`. The data for `c ∘ j` are:

- `V̄_∞ = ConjSpace V_∞` with `ConjSpace.rep ρ_∞` and `conjLie σ _ π_∞`. This is a
  `(𝔤, K_∞)`-module by `IsGKModule.conj`, and it is irreducible by
  `IsIrreducibleGKModule.conj`.
- `Ψ̄ = conjTensorMap (coefficientConj j V) (D.automorphicConjEquiv C) Ψ`, that is,
  `Ψ̄ = c ∘ Ψ ∘ (conj ⊗ c)⁻¹`.

`Ψ̄` is injective by `injective_conjTensorMap`. Its intertwining conditions are as follows.

- `K_∞`: apply `conjTensorMap_comp_rTensor` with `a = ρ_∞(k)`. The hypothesis on `a'` is
  `ConjSpace.rep_equiv`, and the hypothesis on `Λ` is `automorphicConj_automorphicKAction`.
- `𝔤_ℂ`: apply `conjTensorMap_comp_rTensor` with `a = π_∞(x̄)`, using the intertwining
  condition of `Ψ` at `x̄`. The conjugate action at `x` is `π_∞(σ x)` (`conjLie_equiv`). The
  hypothesis on `Λ` is `c(R(x̄) φ) = R(x) φ̄`, which follows from
  `automorphicConj_automorphicLie` and `complexLieConj_complexLieConj`.
- `GG(𝔸_f)`: apply `conjTensorMap_comp_lTensor` with `g = (πf h).baseChange ℂ`, the map
  `1 ⊗ πf(h)` on `ℂ ⊗_{L,j} V`, and `g'` the same map `1 ⊗ πf(h)` on `ℂ ⊗_{L,c∘j} V`. The two
  inner tensor products carry the scalar structures `j` and `c ∘ j`. The hypothesis on `γ` is
  `coefficientConj_baseChange`, and the hypothesis on `Λ` is
  `automorphicConj_automorphicFiniteAction`.

The cohomology condition is
`HarishChandraPair.nontrivial_tensorCohomology_conj` applied to
`γ = coefficientConj j W : ℂ ⊗_{L,j} W → ℂ ⊗_{L,c∘j} W`. Its two hypotheses are
`coefficientConj_coefficientRepresentation`, at the image in `GG(ℝ)` of `k ∈ K_∞`
(`coefficientKRepresentation` is the restriction of `coefficientRepresentation`), and
`coefficientConj_coefficientLie`.
