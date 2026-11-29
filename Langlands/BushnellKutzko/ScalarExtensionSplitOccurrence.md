# A split occurrence of a scalar extension from an eigenvector

Module: `Langlands.BushnellKutzko.ScalarExtensionSplitOccurrence`.

`exists_split_of_eigenvector`: let `σ` be an irreducible finite-dimensional representation of a
group `J` acting by scalars `χ` on a subgroup `H ≤ J` normalized by `J`, with trace zero off `H`.
Let `μ` be a finite-dimensional representation of `J`, and let `N` be a normal finite-index
subgroup of `J` contained in `H` and acting trivially on `σ` and on `μ`. If `μ` contains a nonzero
vector on which `H` acts through `χ`, then there are `J`-equivariant maps `i : σ → μ` and
`p : μ → σ` with `p ∘ i = id`.

The proof:
- `χ` is invariant under conjugation by `J`, by comparing `σ(j a j⁻¹) = σ(j) σ(a) σ(j)⁻¹`.
- The `χ`-eigenspace `E` of `H` in `μ` is therefore a subrepresentation. It is nonzero.
- `HeisenbergCharacter.finrank_intertwiningMap_mul_relIndex` gives
  `dim Hom_J(E, σ) · (J : H) = dim σ · dim E > 0`. So there is a nonzero, hence surjective,
  `J`-map `p₁ : E → σ`.
- A linear section of `p₁` is `N`-equivariant, since `N` acts trivially on both spaces.
  Averaging it over `J/N` with `Langlands.FiniteQuotientAveraging.intertwinerAverage` gives a
  `J`-equivariant section `s`. The inclusion is `i = E ↪ μ` composed with `s`.
- Averaging a linear left inverse of `i` in the same way gives `p`
  (`intertwinerAverage_leftInverse`).

This replaces, in the proof of Bushnell and Kutzko, *The admissible dual of GL(N) via compact
open subgroups* (1993), (5.1.14), printed p. 164, the choice of an irreducible component
containing `η_M`.
