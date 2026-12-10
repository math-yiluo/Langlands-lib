# Factorial growth of iterated Lie derivatives in an infinitesimally unitary module

Module: `Langlands.Representation.RealReductive.InfinitesimalFactorialBound`
(namespace `Langlands.RealReductive.InfinitesimalBound`).

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with `K = R.maximalCompact`,
Lie algebra `𝔤 = R.lieAlgebra = 𝔨₀ ⊕ 𝔭` (`R.realKAlgebra`, `R.pSpace`) and complexification
`𝔤_ℂ`. Let `(ρ, π)` be a `(𝔤_ℂ, K)`-module (`R.IsGKModule ρ π`) on a complex inner product
space `E`. Assume it is admissible and that every `π(1 ⊗ X)`, `X ∈ 𝔤`, is skew-adjoint. For a
suitable basis `Y_a` of `𝔤`, the module proves that words in the operators `π(1 ⊗ Y_a)` grow at
most factorially. This extends the estimate of N. R. Wallach, *Real Reductive Groups I*, Academic
Press, 1988, Lemma 6.A.4.1 (printed pp. 220–221). Wallach assumes that the Casimir operator of
`𝔤` acts by a scalar and bounds the powers `Xⁿ v` of a single `X ∈ 𝔤`. Here the Casimir operator
is only locally finite (from admissibility) and mixed words are bounded. The module checks the
hypotheses of the abstract estimate `Langlands.Analysis.SkewFamilyGrowth.Hyp.exists_bound`. In
that estimate the compact Casimir controls the growth of spectral support, and the Casimir
operator of `𝔤`, which commutes with every `π(1 ⊗ Y_a)`, gives the lower spectral bound on the
word orbit of each vector.

## Definitions

- `IsAdapted Y s`: `Y` is a basis of `𝔤` indexed by `Fin N`, orthonormal for the trace form
  `R.lieTraceForm`, with `Y_a ∈ 𝔭` and `s_a = 1`, or `Y_a ∈ 𝔨₀` and `s_a = -1`.
  `IsAdapted.exists` gives such a basis (from `exists_adapted_orthonormal_basis` in
  `Langlands.Representation.RealReductive.CasimirElement`).
- `casimirOp Y s π = ∑ₐ sₐ π(1 ⊗ Yₐ)²`, the Casimir operator, and
  `kCasimirOp Y s π = -∑ₐ ((1 - sₐ)/2) π(1 ⊗ Yₐ)²`, the Casimir operator of `K`.
- `structConst Y k b a = ⟨Y_b, [Y_k, Y_a]⟩` (trace form), the structure constants of `𝔤` in
  the basis `Y`. `kWeight s a = (1 - s_a)/2`, which is `1` on `𝔨₀` and `0` on `𝔭`.

## Main results

- Cartan decomposition: `maximalCompactAdjoint_mem_pSpace` (`Ad(k) 𝔭 ⊆ 𝔭`),
  `lie_mem_pSpace` (`[𝔨₀, 𝔭] ⊆ 𝔭`), `lie_mem_realKAlgebra` (`[𝔨₀, 𝔨₀] ⊆ 𝔨₀`);
  `IsAdapted.lieTraceForm_adjoint_eq_zero`: the matrix of `Ad(k)` in an adapted basis is block
  diagonal.
- `op_lie`: `π(1 ⊗ [X, Z]) = [π(1 ⊗ X), π(1 ⊗ Z)]`. `op_eq_sum`: the expansion
  `π(1 ⊗ X) = ∑_b ⟨Y_b, X⟩ π(1 ⊗ Y_b)`, using orthonormality.
- `laplacian_eq`: the Laplacian `R.laplacian π Y` of `KFiniteLaplacian` equals
  `casimirOp - 2 kCasimirOp`. `casimirOp_commute`: the Casimir operator commutes with `ρ(k)`.
- `IsAdapted.structConst_antisymm`, `IsAdapted.structConst_eq_zero`: for `Y_k ∈ 𝔨₀` the
  structure constants are antisymmetric in `(a, b)` and vanish between `𝔨₀` and `𝔭`.
  `cOp_eq` identifies the abstract operator `cOp` with `casimirOp`.
- `hyp`: the family `D_a = π(1 ⊗ Y_a)` with `structConst Y` and `kWeight s` satisfies
  `SkewFamilyGrowth.Hyp`.
- `exists_word_bound`: there is `c` such that for every `v` there is `C` with
  `‖π(1 ⊗ Y_{a₀}) ⋯ π(1 ⊗ Y_{a_{n-1}}) v‖ ≤ C cⁿ n!` for all `n` and all words `a`.

## Proofs

The fields of `Hyp` are verified as follows.
- `skew` is the hypothesis. `comm` is `op_lie` followed by `op_eq_sum`. `weight`, `skewA` and
  `block` follow from adaptedness. The bracket relations of the Cartan decomposition and the
  invariance of the trace form give antisymmetry and the vanishing of the mixed constants.
- `kfin`: a vector lies in a finite-dimensional `K`-stable subspace (`K`-finiteness,
  `exists_finiteDimensional_stable_le`). Such a subspace is stable under `π(1 ⊗ W)` for
  `W ∈ 𝔨₀` (`dπ_mem_of_forall_mem`, from `Langlands.Representation.RealReductive.EnvelopingCenterLaplacian`).
- `cfin`: the Casimir operator commutes with `K` (`casimirOp_commute`, by the `K`-equivariance
  of `π` and the orthogonality of `Ad(k)`). Admissibility then gives, for each vector, a
  nonzero polynomial in it that annihilates the vector (`exists_poly_annihilating_of_commute`,
  Cayley–Hamilton on the finite-dimensional `K`-intertwiners). `isLocallyFinite_of_poly`
  converts this to local finiteness.
- `ccomm`: the Casimir element lies in the center of the enveloping algebra
  (`casimir_mem_envelopingCenter`). Applying the lift of `π` to the enveloping algebra shows
  that `casimirOp` commutes with each `π(1 ⊗ Y_a)`.

`exists_word_bound` is then `Hyp.exists_bound`.
