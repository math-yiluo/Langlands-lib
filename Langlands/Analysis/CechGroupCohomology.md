# Group cohomology computed by an equivariant Čech cover

This file computes the group cohomology of a group `Γ` from the ordered Čech complex of a
family of sets indexed by `Γ` itself, and derives a finiteness criterion. It uses the ordered
Čech complex `CechSimplex U p`, `cechDifferential U W p` of the module
`Langlands.Analysis.ConvexCoverCechStatement`. Exactness of that complex is a hypothesis
here; this file does not prove it.

## The complex

`face_face_of_le` is the simplicial identity for the faces of ordered simplices: for `i ≤ j`,
deleting vertex `j + 1` and then vertex `i` gives the same simplex as deleting vertex `i`
and then vertex `j`. From it, `cechDifferential_cechDifferential` proves `δ ∘ δ = 0` for
cochains with values in any additive commutative group. The terms of `δ (δ c)` are split
according to the order of the two deleted vertices, and the two halves cancel.

## Families indexed by a group

Let `Γ` be a group and `U : Γ → Set X`. `IsCechTranslationInvariant U` says that the ordered
nerve is stable under left translation of the indices: if `U σ₀ ∩ ⋯ ∩ U σ_p` is nonempty,
so is `U (g σ₀) ∩ ⋯ ∩ U (g σ_p)`. This holds when `U γ = γ · U₁` for an action of `Γ` on
`X`. Then `CechSimplex.translate hU g σ = (g σ₀, …, g σ_p)` is an action of `Γ` on simplices
that commutes with the faces (`translate_one`, `translate_translate`, `face_translate`).

For a field `k` and a representation `ρ` of `Γ` on a `k`-vector space `W`:

* `cechCochainRep hU k ρ p` is the representation on `p`-cochains with
  `(g · c)(σ) = ρ g (c (g⁻¹ σ))`. The differential `cechDifferentialLinear U k W p`
  commutes with it (`cechDifferential_cechCochainRep`).
* `cechCocycles U k W p` is the kernel of the differential, and `cechCocycleRep hU k ρ p` is
  the representation on it. `cechCocycleInclusion` and `cechDifferentialHom` are the
  inclusion `Zᵖ → Cᵖ` and the differential `Cᵖ → Zᵖ⁺¹` as morphisms in `Rep k Γ`. Their
  composite is zero, and `cechResolution_shortExact` proves that `0 → Zᵖ → Cᵖ → Zᵖ⁺¹ → 0`
  is short exact when every `(p + 1)`-cocycle is a coboundary.
* `cechConstant` sends `w` to the constant `0`-cocycle `w`. If `U 1` is nonempty and every
  `0`-cocycle is constant, this map is bijective (`cechConstant_bijective`). Injectivity is
  evaluation at the `0`-simplex `(1)`. The map is then an isomorphism `Rep.of ρ ≅ Z⁰` in
  `Rep k Γ` (`cechConstantIso`).

## Acyclicity of the cochains

`groupCohomology_isZero_cechCochainRep` proves `H^{n+1}(Γ; Cᵖ) = 0` for every `p` and `n`.
Let `C` be the representation coinduced from the trivial subgroup with coefficients `Cᵖ`,
that is, functions `f : Γ → Cᵖ` with `(h · f)(x) = f(x h)`. The map `j c = (x ↦ x · c)` is
equivariant into `C`. The map
`π f = (σ ↦ ρ(σ₀) (f(σ₀⁻¹)(σ₀⁻¹ σ)))`, built from the first vertex `σ₀` of `σ`, is
equivariant back to `Cᵖ`, and `π ∘ j = id`. So `Cᵖ` is a retract of a coinduced
representation. The Library theorem `groupCohomology_isZero_succ_of_coinduced_retract`
(module `Langlands.Representation.Homological.GroupCohomologyDimensionShift`) then gives the
vanishing. The construction only uses the free action of `Γ` on the vertices.

## Invariant cochains and finiteness

`nonempty_groupCohomologyEquivCechInvariants` assumes three things: `U 1` is nonempty, every
`0`-cocycle is constant, and every `(p + 1)`-cocycle is a coboundary. It then gives an
isomorphism from `H^{q+1}(Γ; W)` to the `Γ`-invariant `(q + 1)`-cocycles modulo the images
of the invariant `q`-cochains. The proof applies the Library theorem
`nonempty_groupCohomologyEquivInvariantResolution` (same module) to the short exact
sequences above, whose middle terms are acyclic, and transports along `cechConstantIso`. This
is the standard computation of group cohomology by a resolution by acyclic modules.

An invariant cochain is determined by its values on the simplices with first vertex `1`:
`eq_zero_of_mem_invariants` gives `c(σ) = ρ(σ₀) (c(σ₀⁻¹ σ))`. If
`{γ | U 1 ∩ U γ ≠ ∅}` is finite, there are only finitely many such simplices, because every
vertex of one lies in that set. Hence the invariant cochains of each degree are
finite-dimensional when `W` is (`finite_invariants_cechCochainRep`).

`finite_groupCohomology_of_cechCover` concludes that `H^q(Γ; W)` is finite-dimensional for
every `q` when `W` is finite-dimensional. It assumes that the nerve is translation
invariant, that `U 1` is nonempty and meets only finitely many `U γ`, and that the augmented
ordered Čech complex with coefficients in `W` is exact. In degree `0` it uses the
identification of `H⁰` with the invariants, a subspace of `W` (Mathlib's
`groupCohomology.H0Iso`). In degree `q + 1` it uses the isomorphism above: the invariant
cocycles are a subspace of the finite-dimensional invariant cochains, and the quotient is
finite-dimensional.
