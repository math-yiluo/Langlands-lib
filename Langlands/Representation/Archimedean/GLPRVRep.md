# Representations of `𝔤𝔩_n(ℂ)` as modules over `U(𝔤𝔩_n(ℂ))`

`Langlands/Representation/Archimedean/GLPRVRep.lean` provides the passage between Lie algebra
representations and modules over the enveloping algebra, and the involution `θ`.

## Definitions and results

- `RepMod σ`: for a representation `σ : 𝔤𝔩_n(ℂ) → End(W)`, the space `W` viewed as a module over
  `U(𝔤𝔩_n(ℂ))` through the algebra map `UniversalEnvelopingAlgebra.lift ℂ σ`.
  - `RepMod.of` identifies `W` with `RepMod σ`.
  - `RepMod.ι_smul_of`, `RepMod.eU_smul_of`: `ι(Y)` acts by `σ(Y)`.
  - `RepMod σ` is finite-dimensional when `W` is.
- `actLie X`: for a module `X` over `U(𝔤𝔩_n(ℂ))`, the representation `Y ↦ (ι Y • ·)`.
  `lift_actLie_apply` shows that its enveloping algebra action is the given module action.
- `thetaLie`: the involution `θ(X)_{ij} = X_{n-1-i, n-1-j}`, conjugation by the antidiagonal
  permutation matrix (`Matrix.reindexAlgEquiv` along `Fin.revPerm`). It satisfies
  `θ(θ X) = X` (`thetaLie_thetaLie`) and `θ(E_pq) = E_{n-1-p, n-1-q}` (`thetaLie_single`).

## Role

Twisting a representation `σ` by `θ`, i.e. passing to `σ ∘ θ`, exchanges highest weight vectors
of weight `μ` with lowest weight vectors of weight `μ ∘ rev`.
