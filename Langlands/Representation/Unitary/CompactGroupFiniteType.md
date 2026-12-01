# Finite-dimensional invariant subspaces and `K`-types for compact groups

The module `Langlands.Representation.Unitary.CompactGroupFiniteType` proves that a unitary
representation of a compact group on a nonzero Hilbert space has a nonzero finite-dimensional
invariant subspace, and deduces that, for a compact subgroup `K` of a topological group `G`, some
irreducible unitary matrix representation of `K` occurs in every unitary representation of `G`
on a nonzero Hilbert space. All declarations are in the namespace `Langlands.CompactUnitary`.

Representations are monoid homomorphisms `π : K →* (E →L[ℂ] E)` into the bounded operators on a
complex Hilbert space `E`. They are assumed unitary in the form
`⟪π k x, π k y⟫ = ⟪x, y⟫` (`hinner`), and strongly continuous: every orbit map `k ↦ π k x` is
continuous (`hcont`).

## The averaged rank-one operator

Let `K` be a compact topological group with its Borel σ-algebra and `μK` the Haar probability
measure `Langlands.Analysis.compactProbabilityHaar K` (module
`Langlands.Representation.Unitary.CompactIsometricAverage`).

- `orbitRankOne π v k` is the rank-one operator `x ↦ ⟪π k v, x⟫ π k v`
  (Mathlib's `InnerProductSpace.rankOne ℂ (π k v) (π k v)`); it is continuous in `k`
  (`continuous_orbitRankOne`) and hence Bochner integrable (`integrable_orbitRankOne`).
- `orbitAverage π v = ∫ k, orbitRankOne π v k ∂μK`, an element of `E →L[ℂ] E`; by
  `orbitAverage_apply`, `orbitAverage π v x = ∫ k, ⟪π k v, x⟫ • π k v ∂μK`.
- `isCompactOperator_orbitAverage`: it is a compact operator. The rank-one operators are compact,
  the compact operators form a closed convex set (`isClosed_setOfPred_isCompactOperator`), and a
  Bochner integral with respect to a probability measure lies in every closed convex set
  containing the integrand (`Convex.integral_mem`).
- `isSymmetric_orbitAverage`: it is symmetric (self-adjoint), by moving the inner product inside
  the integral.
- `orbitAverage_comm`: it commutes with every `π h`, by the left invariance of `μK` (substitute
  `k ↦ h⁻¹ k`) and unitarity.
- `inner_orbitAverage_self`, `orbitAverage_ne_zero`:
  `⟪v, orbitAverage π v v⟫ = ∫ k, ‖⟪π k v, v⟫‖² ∂μK`, which is positive for `v ≠ 0` because the
  continuous integrand is nonnegative and positive at `k = 1`. So `orbitAverage π v ≠ 0`.
- `exists_finiteDimensional_invariant`: on a nontrivial `E` there is a submodule `V ≠ ⊥` of finite
  dimension with `π k x ∈ V` for all `k` and `x ∈ V`. A nonzero compact symmetric operator has a
  nonzero eigenvalue (`ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero`), its
  eigenspace is finite-dimensional (`ContinuousLinearMap.finite_dimensional_eigenspace`), and it
  is invariant since the operator commutes with `π`.

## A `K`-type occurs

- `restrictHom π V hV`: the restriction of `π` to an invariant submodule `V`, as a monoid
  homomorphism into `Module.End ℂ V`.
- `exists_irreducible_intertwiner`: let `G` be a topological group, `π : G →* (E →L[ℂ] E)`
  unitary and strongly continuous on a nonzero Hilbert space `E`, and `K` a subgroup of `G` with
  `IsCompact (K : Set G)`. Then there are `d : ℕ` and `τ : K →* Matrix (Fin d) (Fin d) ℂ` such that
  `τ` is continuous, `τ k ∈ Matrix.unitaryGroup (Fin d) ℂ` for all `k`, the only subspaces of
  `Fin d → ℂ` invariant under all `τ k` are `⊥` and `⊤`, and some nonzero `T` lies in
  `Langlands.Archimedean.intertwiners π K d τ` (that is, `T (τ k *ᵥ x) = π k (T x)`).

  Proof. `K` is a compact space with its Borel σ-algebra, and `π` restricts to it. Among the
  nonzero finite-dimensional `K`-invariant submodules (which exist by
  `exists_finiteDimensional_invariant`) choose `V` of minimal dimension `d` (`Nat.find`); then
  every nonzero invariant submodule of `V` equals `V`. Let `b` be an orthonormal basis of `V`
  (`stdOrthonormalBasis`) and `τ k` the matrix of `π k` restricted to `V` in `b`, so
  `τ k i j = ⟪b i, π k (b j)⟫`. Then:
  - `τ` is continuous, since its entries are continuous in `k`;
  - `star (τ k) = τ k⁻¹` by unitarity of `π`, so `τ k` is unitary;
  - `T : (Fin d → ℂ) → E`, the inverse of the coordinate map of `b` followed by the inclusion of
    `V`, is injective and satisfies `T (τ k *ᵥ x) = π k (T x)`;
  - if `W ≠ ⊥` is `τ`-invariant, then `T(W)` is a nonzero invariant submodule of `V`, hence equals
    `V`, and injectivity of `T` gives `W = ⊤`;
  - `T ≠ 0` because `V ≠ ⊥`.

No second countability of `G` or `K` and no separability of `E` is needed.

## Provenance

The averaged rank-one operator and the eigenspace argument are those of the proof of the
Peter–Weyl decomposition in G. B. Folland, *A course in abstract harmonic analysis*, 2nd ed.
(2015), registered `folland-2015-abstract-harmonic-analysis-second`: Lemma 5.1 (printed
pp. 135–136, PDF pp. 148–149) defines `T v = ∫ ⟨v, π(x) u⟩ π(x) u dx` and shows that it is
compact, positive and commutes with `π`, and the proof of Theorem 5.2 (printed p. 136, PDF
p. 149) takes the finite-dimensional eigenspace of a nonzero eigenvalue. In the Lean proof,
compactness of the integral comes from the closedness and convexity of the set of compact
operators rather than from Folland's approximation by finite-rank Riemann sums. The passage from
a finite-dimensional invariant subspace to an irreducible matrix representation (a subspace of
minimal dimension) is the standard argument, here in the form required by
`Langlands.Analysis.HasIsotypicPolynomialIdentities`.
