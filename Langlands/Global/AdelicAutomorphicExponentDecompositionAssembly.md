# Normalized exponent decomposition on adelic parabolic quotients

`Langlands.Global.adelicAutomorphicExponentDecomposition` proves
`Langlands.Global.AdelicAutomorphicExponentDecompositionStatement` with no hypotheses.

The statement is Mœglin–Waldspurger I.3.1–I.3.2 in the normalization of Delorme (3.2).
Let `ψ` be an automorphic function on `U_P(𝔸) M_P(F) \ G(𝔸)` for a standard parabolic `P` of a
compatible family. Automorphy is taken with respect to `K_∞ = K ∩ G(𝔸_∞)`, the closed embedding
`rho` and the smooth structure `hsmooth`, where `K` is any maximal compact subgroup with
`P_∅(𝔸) K = G(𝔸)`. Then `ψ = ∑_{λ ∈ s} c λ` for a finite set `s` of complex parameters
`λ ∈ 𝔞_{P,ℂ}^* = ℂ ⊗ X^*(P)`. Each `c λ` is automorphic on the same quotient for the same data
and satisfies `c λ (a g) = a^{λ + ρ_P} p_g(H_P(a))` for `a ∈ 𝔄_P`. Here `p_g` is a polynomial
whose degree is bounded independently of `g`.

## Proof

The proof is one application of two Library theorems.

- `Langlands.Global.adelicNormalizedExponentDecompositionReduction` (module
  `Langlands.Global.AdelicNormalizedExponentDecompositionReduction`) proves
  `AdelicNormalizedExponentDecompositionReductionStatement`, the implication
  `ParabolicHarishChandraFinitenessStatement.{0} → AdelicAutomorphicExponentDecompositionStatement`.
  It takes the decomposition into components with generalized unnormalized exponents given by
  `exists_exponentDecomposition_of_parabolicHarishChandraFiniteness`. It then relabels the finite
  index set by subtracting the half-modulus parameter `ρ_P` from each exponent.
- `Langlands.Automorphic.GroupSchemeFunctions.parabolicHarishChandraFiniteness` (module
  `Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof`) proves
  `ParabolicHarishChandraFinitenessStatement` at every universe. It is used here at universe `0`,
  the universe required by the reduction.

The theorem is the reduction applied to the finiteness theorem.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995),
  §I.3, I.3.1–I.3.2. `moeglin-waldspurger-1995-cuspidal-components`.
- P. Delorme, *On the spectral theorem of Langlands* (2023), (3.2).
  `delorme-2023-spectral-theorem-langlands`.
