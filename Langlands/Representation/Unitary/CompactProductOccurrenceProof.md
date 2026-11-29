# Irreducible occurrence from compact products of convolutions

The module `Langlands.Representation.Unitary.CompactProductOccurrenceProof`
proves `Langlands.Analysis.CompactProductOccurrenceStatement` as the theorem
`Langlands.Analysis.compactProductOccurrence`, with the universe parameters
`uG`, `uD` and `uE` of the two groups and of the Hilbert space left free.
The mathematical route is the compact-convolution argument of Getz and Hahn,
*An Introduction to Automorphic Representations* (2024), Lemma 9.3.1 and
Corollary 9.3.2, printed p. 247 (one-based PDF p. 259), registered as
`getz-hahn-2024-automorphic-representations`.

## Auxiliary results

- The private lemma `exists_symmetric_convolution` shows: for a unitary
  action `π` of `G` with continuous orbit maps, a left Haar measure `μ` and a
  nonzero vector `x`, there is `f : C_c(G, ℂ)` whose integrated operator
  `integratedIsometricAction μ π … f` is symmetric and does not kill `x`.
  `Langlands.Analysis.rightHaarHermitianApproximation` gives continuous,
  compactly supported, nonnegative weights `fₙ` whose integrated operators
  against the right Haar measure `μ.inv` are symmetric and converge strongly
  to the identity. Since `Aₙ x → x ≠ 0`, some `Aₙ x` is nonzero. The first
  half of `Langlands.Haar.haarInversionDensity`,
  `μ.inv = μ.withDensity Δ` with `Δ` the modular character, rewrites `Aₙ` as
  the operator integrated against `μ` with the weight `g ↦ Δ(g) fₙ(g)`. That
  weight is continuous, because the modular character is continuous
  (`Langlands.Haar.continuous_modularCharacter_of_locallyCompact`), and has
  compact support.
- The theorem `Langlands.Analysis.commute_integratedIsometricAction` shows
  that a bounded operator `Y` commuting with every `π g` commutes with every
  integrated operator `integratedIsometricAction μ π … f`. The proof moves `Y`
  inside the Bochner integral (`ContinuousLinearMap.integral_comp_comm`).
  Here `G` needs only a group and measurable structure and `E` is any
  complex Banach space.

## Proof of the main theorem

Write `σ(f)` and `τ(b)` for the integrated operators of the two actions
against `μ` and `ν`.

1. Choose a nonzero vector `x` (the space is nontrivial). By
   `exists_symmetric_convolution` for `τ`, there is a weight `b` with
   `B = τ(b)` symmetric and `B x ≠ 0`. Applying the lemma again, to `σ` and
   the vector `B x`, gives a weight `a` with `A = σ(a)` symmetric and
   `A (B x) ≠ 0`. So `K = A * B` is nonzero.
2. `B` commutes with each `σ g`: apply
   `commute_integratedIsometricAction` to `τ` and the operator `σ g`, which
   commutes with every `τ d` by hypothesis. Applying the same theorem to `σ`
   and `B` then shows that `B` commutes with `A`, and hence with `K`. As `A`
   and `B` are symmetric and commute, `K` is symmetric. By the
   compact-product premise, `K` is compact.
3. A compact symmetric operator whose eigenvalues are all zero is zero
   (`ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero`). So `K`
   has a nonzero eigenvalue `l`, and its eigenspace `L` is finite-dimensional
   (`ContinuousLinearMap.finite_dimensional_eigenspace`) and nonzero.
4. `B` maps `L` into itself because `B` commutes with `K`. The restriction of
   `B` to the nonzero finite-dimensional complex space `L` has an eigenvalue
   `c` with an eigenvector `z` (`Module.End.exists_eigenvalue`). The
   eigenvalue `c` is nonzero: if `c = 0` then `l z = K z = A (B z) = 0`,
   contradicting `l ≠ 0` and `z ≠ 0`.
5. Let `V` be the full `c`-eigenspace of `B` in `E`. It contains `z`, so it is
   nonzero. It is the kernel of `B - c • id`, hence closed. It is
   `σ`-invariant, because `B` commutes with each `σ g`.
6. For every weight `f` on `G`, the restriction of `σ(f)` to `V` is compact.
   On `V` one has `σ(f) ∘ B = c • σ(f)`. The left side restricted to `V` is
   compact because `σ(f) ∘ τ(b)` is compact by the premise. Multiplying by
   `c⁻¹` gives the restriction of `σ(f)` itself.
7. `Langlands.Analysis.invariantSubspaceDiscreteDecomposition` applied to `σ`
   and `V` gives a family `𝒜` of irreducible closed `σ`-invariant subspaces
   of `V` whose span has closure `V`. The family is nonempty: if it were
   empty, the closure of its span would be `⊥`, but `V ≠ ⊥`. Any member `W`
   of `𝒜` is nonzero, closed, `σ`-invariant and irreducible, which is the
   conclusion of the statement.

Of the compact-product premise, the proof uses only the products
`σ(f) ∘ τ(b)` with the single weight `b` chosen in step 1: with `f = a` in
step 2 and with every `f` in step 6. The theorem depends on the standard
axioms `propext`, `Classical.choice` and `Quot.sound` only.
