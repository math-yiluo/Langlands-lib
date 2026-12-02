# Transport of Hecke algebras and characters along an isomorphism of groups

Module `Langlands.Representation.Hecke.CornerTransport`.

Let `e : G ≃ₜ* H` be an isomorphism of topological groups, `μ` a measure on `G` and `ν` a
measure on `H` with `MeasurePreserving e μ ν`. Write `e^* f = f ∘ e` for the pullback
`Hecke.TestFunction.pullback e.toHomeomorph` of a locally constant compactly supported function
`f` on `H`, and `ρ ∘ e` for the pullback `ρ.comp e.toMonoidHom` of a representation `ρ` of `H`.

## Results

- `Hecke.integratedAction_pullback`: for a smooth `ρ`, the integrated operator of `e^* f` on
  `ρ ∘ e` (for `μ`) is the integrated operator of `f` on `ρ` (for `ν`).
- `Hecke.pullback_convolution`: `e^* (f * g) = e^* f * e^* g`, with convolution for `ν` on the
  left and for `μ` on the right.
- Let `K ≤ G` and `L ≤ H` be compact open subgroups with `x ∈ K ↔ e x ∈ L`, and let `μ`, `ν`
  be Haar measures.
  - `Hecke.HeckeAlgebra.Corner.pullback_mem_biInvariant`: `e^*` maps `L`-bi-invariant functions
    to `K`-bi-invariant functions.
  - `Hecke.HeckeAlgebra.Corner.pullback : Corner ν L hL →ₐ[ℂ] Corner μ K hK` is `e^*` as a
    homomorphism of unital algebras between the Hecke algebras of `L` and `K`;
    `pullback_injective` and `pullback_surjective` show that it is bijective.
- `Character.distribution_pullback`: for admissible `ρ`, the distribution character of `ρ ∘ e`
  for `μ` at `e^* f` is the distribution character of `ρ` for `ν` at `f`.
- `Character.cornerTestFunction_pullback` and
  `Character.distribution_cornerTestFunction_pullback`: the same for elements of the Hecke
  algebra of `L`, read as test functions by `Character.cornerTestFunction`.

## Proofs

The integrand of the integrated action of `e^* f` on `ρ ∘ e` is the composition with `e` of the
integrand for `f` and `ρ`, so `AlgebraicIntegral.integral_comp_measurePreserving` gives the
first result; the character identity follows by taking traces. For the convolution, the change
of variables `z = e y` in `∫ f(z) g(z⁻¹ e(x)) dν(z)` uses that `e` is a measurable embedding and
a group homomorphism. The unit of the Hecke algebra of `L` is the indicator of `L` divided by
`ν(L)`; its pullback is the indicator of `K = e⁻¹(L)` divided by `ν(L) = μ(K)`.
