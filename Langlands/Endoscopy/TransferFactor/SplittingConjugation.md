# χ-data embeddings under conjugation of the Γ-splitting by a Γ-invariant element

Module `Langlands.Endoscopy.TransferFactor.SplittingConjugation`.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §2.6, (2.6.1).

## Statement

In a matrix model `grp ⊆ GL_n(ℂ) × W` of an L-group, let `j`, `x`, `s₀` be the torus
embedding, simple root homomorphisms and section of a Γ-splitting (the lemmas do not use
`IsDualSplitting` itself), and let `g` be an element of the dual group (`(g, 1) ∈ grp`) that
commutes with the section `s₀`. Put `j' = Int g ∘ j` and let `x'` agree with `Int g ∘ x` on the simple
roots of the base `b`. LS (2.6.1): replacing the Γ-splitting by its conjugate under a Γ-invariant
element replaces each χ-data embedding `ξ_T` by `Int g ∘ ξ_T`.

`IsChiEmbedding.conj` proves this in the matrix model. If `c` is the matrix part of a χ-data
embedding for `(P, b, j, x, s₀)` (`IsChiEmbedding`), then `w ↦ g c(w) g⁻¹` is the matrix part of
a χ-data embedding for `(P, b, j', x', s₀)`, with the same χ-data and the same choices
`(Λ, S, v₀, v₁)` of the cochain `r_p`.

## Proof

Each ingredient of `IsChiEmbedding` is carried over by `Int g`:

* `conj_mem_of_mem`: `Int g` preserves `grp ∩ (GL_n × 1)`.
* `IsDualRootHom.conj`: a root homomorphism `u` for `j` and the character `y` gives the root
  homomorphism `Int g ∘ u` for `j'` and `y`.
* `IsDualSimpleTitsElement.conj`: a simple Tits element
  `m = x_i(1) u(-1) x_i(1)` for `(j, x)` gives `g m g⁻¹ = x'_i(1) (Int g ∘ u)(-1) x'_i(1)` for
  `(j', x')`. It acts on `j'(T̂)` as the simple reflection because `m` does so on `j(T̂)`.
* `IsDualTitsElement.conj`: the product over a reduced word is carried over factor by factor.
  The same word and the same length bound are used. Every letter of the word lies in the base,
  so `x'` agrees with `Int g ∘ x` at each letter.
* `IsGaloisWeylTwist.conj`: because `g` commutes with `s₀(w)`, conjugating
  `Int(m s₀(w))` by `g` gives `Int(g m g⁻¹ · s₀(w))`, which acts on `j'(T̂)` through the Galois
  action exactly as `Int(m s₀(w))` does on `j(T̂)`.
* `IsChiEmbedding.conj`: if `c(w) = j(r_p(w)) m s₀(w)`, then
  `g c(w) g⁻¹ = j'(r_p(w)) (g m g⁻¹) s₀(w)`, using `g s₀(w) g⁻¹ = s₀(w)`. The cochain `r_p`
  depends only on the χ-data, the root pairing and the base, which do not change.
