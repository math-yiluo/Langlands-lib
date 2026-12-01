# Continuity of a compact-picture coefficient in the unramified twist

Let `G` be a locally compact non-archimedean group with a semidirect decomposition
`P = M ⋉ U` (`h : IsSemidirectDecomposition P M U`) in which `P` and `U` are closed (`hP`,
`hU`) and the Levi projection `P → M` is continuous (`hr`). Let `K` be a compact (`hK`) open
subgroup such that `G = P K` (`hPK`), `ν` a family of continuous (`hν`) norm characters of `M`,
and `A` a smooth representation of `M`. For an unramified character `χ` of `M` (with respect to
`ν`), `productInducedCompactEquiv … χ A` identifies the product induction of `A ⊗ χ` with the
compact picture `I^{K×K}_{K∩P×K∩P}(A ⊗ Ǎ)`, which does not depend on `χ`. So a fixed compact
picture `φ` gives an element `Φ_χ` of the product induction of `A ⊗ χ` for every `χ`. This
module proves that the coefficient `E^G_P Φ_χ (g) = coefficientMap … Φ_χ g` at a fixed point
`g ∈ G` depends continuously on `χ`, along continuous families of characters of constant
modulus.

This is the elementary half of the regularity of the coefficient map in the induced
parameter: for fixed `φ`, the diagonal integral over `K` that computes the coefficient has an
integrand of the form `χ(a) w`, and the dominated convergence theorem applies.

## Results

- `integrand_compactEquiv_symm_eq_character_mul`: for a fixed compact picture `φ`, `g ∈ G` and
  `k ∈ K` there are `a ∈ M` and `w ∈ ℂ` such that, for every unramified character `χ`, the
  diagonal integrand at `k` of `Φ_χ` (`integrand … g Φ_χ k`) equals `χ(a) w`.

  Proof: `product_compact_factorization` writes `(k g, k) = p l` with `p ∈ P × P` and
  `l ∈ K × K`. By `productInducedCompactEquiv_symm_mul`, the value of `Φ_χ` at `p l` is the
  inducing action of `p` on the twisted tensor `φ(l)`. `productCompactTwistTensorEquiv_inducing`
  and `productCompactTwistTensorEquiv_pairing` move the twist out of the pairing. The scalar
  that comes out is `χ` evaluated at `a = pr(p₁) pr(p₂)⁻¹`, where `pr` is the projection
  `P → M`. The remaining factor `w` is the pairing of the untwisted inducing action on `φ(l)`,
  which does not involve `χ`.

The three continuity results below share further hypotheses, which the coefficient map
`coefficientMap` needs: `G` is second countable and Hausdorff and carries its Borel measurable
structure, `P` is locally compact, the decomposition `G = P K` is also given in membership form
(`hPK'`), `G` is unimodular (`hG`: its modular character is trivial), and the modular character
of `P` is the modulus of `U` (`hδ`).

- `continuousAt_compactCoefficient_twist`: let `X` be a first-countable space and
  `c : X → unramifiedCharacters ν` a family continuous at `x₀`, with
  `‖c x (m)‖ = ‖c x₀ (m)‖` for all `x` and `m ∈ M`. Assume that each twist `A ⊗ c x` is
  admissible (`hA`). Then `x ↦ coefficientMap … Φ_{c x} g` is continuous at `x₀`.

  Proof: `coefficientMap_integral` writes the coefficient as the integral over `K` of the
  diagonal integrand. By the previous lemma the integrand at `x` is `(c x)(a k) w k`. Its norm
  equals the norm of the integrand at `x₀`, which is integrable by `integrand_integrable`. The
  integrand is continuous in `x` at `x₀` for each `k`. Dominated convergence for families on
  a first-countable space (`continuousAt_of_dominated`) then gives continuity.
- `continuous_compactCoefficient_twist`: for a continuous family `c` of unitary unramified
  characters (`‖c x (m)‖ = 1`) on a first-countable space with every twist `A ⊗ c x`
  admissible (`hA`), `x ↦ coefficientMap … Φ_{c x} g` is continuous. This is the previous
  lemma at every point.
- `continuous_compactCoefficient_comp_twist`: the same statement, written with the composite
  linear map `coefficientMap … ∘ₗ (productInducedCompactEquiv … (c x) A).symm` applied to
  `φ`. This is the form in which compact-picture coefficients such as
  `lowerCompactCoefficient` are defined.
