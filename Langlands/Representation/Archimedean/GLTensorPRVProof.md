# Proof of the PRV component for `𝔤𝔩_n(ℂ)`

`Langlands/Representation/Archimedean/GLTensorPRVProof.lean` proves
`Langlands.Archimedean.GLPRV.PRVComponentStatement` (theorem `prvComponent`).

The statement: let `σ₁`, `σ₂` be representations of `𝔤𝔩_n(ℂ)` on finite-dimensional complex
vector spaces `W₁`, `W₂`, with highest weight vectors `w₁`, `w₂` of weights `μ₁`, `μ₂`. Let `τ`
be a permutation such that the real parts of `ν_p = μ₁(τ p) + μ₂(n-1-τ p)` decrease. Then
`W₁ ⊗ W₂` contains a highest weight vector of weight `ν` for `σ₁ ⊗ 1 + 1 ⊗ σ₂`.

## Proof

The proof works with lowest weight vectors. Twisting by `θ` (`thetaLie`, `lowest_of_highest`)
turns highest weight vectors of weight `μ` into lowest weight vectors of weight `μ ∘ rev`. Put
`ξ₁ = μ₁ ∘ rev`, `ξ₂ = μ₂ ∘ rev` and `ζ = ν ∘ rev`.

1. **Embeddings.** For `σ₁ ∘ θ`, `w₁` is a lowest weight vector of weight `ξ₁`. With the gaps
   `k₁` from `exists_lowest_data`, `quotLift` gives an injective module map
   `j₁ : Q(ξ₁) → W₁^θ`. In `W₂^θ`, `exists_highest_of_lowest` gives a vector `b` killed by the
   strictly upper triangular matrix units, of weight `ξ₂ ∘ rev`. For `σ₂` it is a lowest weight
   vector of weight `ξ₂` (`lowest_of_twisted_highest`), which gives an injective
   `j₂ : Q(ξ₂) → W₂`.
2. **The module `C`.** `ζ` has integral differences and increasing real parts, hence natural
   gaps (`exists_gap_of_intDiff`). Let `C = Q(ζ)`; its generator is nonzero (`qgen_ne_zero`).
3. **The extremal vector.** The weight `ν' = ξ₁ + ξ₂ ∘ rev` is a permutation of `ζ`, so `C` has
   a vector `c ≠ 0` of weight `ν'` (`exists_isWt_perm`). Moreover
   `Re(ν'_{i+1} - ν'_i) ≤ k₁ i`, so the norm bound gives `E_{i,i+1}^{k₁ i + 1} c = 0`
   (`IsLowestCyclic.pow_smul_eq_zero_of_normSq`).
4. **The map `Φ`.** `exists_upEquivariant` gives `L : Q(ξ₁) → C` commuting with `𝔫⁺`, with
   `L(qgen) = c`. In `Hom(Q(ξ₁), C)^θ` it is a nonzero lowest weight vector of weight
   `(ν' - ξ₁) ∘ rev = ξ₂` (`IsLowestCyclic.homθ_isWt`). By `rel_of_gap`, `quotLift` gives a
   module map `Φ : Q(ξ₂) → Hom(Q(ξ₁), C)^θ` with `Φ(qgen) = L`.
5. **The lowest weight vector.** `Φ(qgen)(qgen) = c ≠ 0`, so `exists_lowest_tensorθ` gives a
   nonzero lowest weight vector `v` of weight `ζ` in `Q(ξ₁) ⊗ Q(ξ₂)^θ`.
6. **Transfer** (`highest_of_lowest_tensor`). The image of `v` under `j₁ ⊗ j₂` is nonzero, since
   tensor products of injective maps of vector spaces are injective
   (`TensorProduct.map_injective_of_flat_flat`). The maps intertwine `Y ⊗ 1 + 1 ⊗ θ(Y)` with
   `σ₁(θ Y) ⊗ 1 + 1 ⊗ σ₂(θ Y)`. Writing `E_pq = θ(E_{n-1-p, n-1-q})`, the image is killed by the
   `E_pq` with `p < q` and has weight `ζ ∘ rev = ν`.

The proof uses the modules `GLPRVSl2`, `GLPRVVermaFree`, `GLPRVLowestBasic`,
`GLPRVLowestWeights`, `GLPRVLowestFinite`, `GLPRVLowestCore`, `GLPRVSingular`,
`GLPRVPresentation`, `GLPRVRep`, `GLPRVModules`, `GLPRVNorm`, `GLPRVHom`, `GLPRVCentral` and
`GLPRVTensor`. It also uses the Library's lower Verma modules (`LowerVerma`, `LowerVermaPBW`,
`LowerVermaCentral`) and `GelfandSeparation.exists_perm_of_gel_eq`.

## Sources

- The statement: K. R. Parthasarathy, R. Ranga Rao and V. S. Varadarajan, *Representations of complex semi-simple Lie groups and Lie algebras*, Ann. of Math. (2) 85 (1967), 383–429, Corollary 1 to Theorem 2.1, formula (2.26), p. 394. The proof here is
  the module-theoretic route described above; it does not follow the proof in that paper.
- The structure of the modules `Q(ξ)`: J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in Mathematics 9, Springer, §21.2, Theorem (p. 113) and §21.4, Theorem
  (p. 115), with highest and lowest weights exchanged.
