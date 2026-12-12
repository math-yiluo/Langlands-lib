# Vanishing of Euler–Poincaré numbers from a Casimir element (Wigner's lemma)

Module: `Langlands.Representation.RealReductive.EulerPoincareCasimirVanishing`, namespace
`Langlands.RealReductive.RealReductiveGroup`.

Let `(ρ, π)` be a `(𝔤_ℂ, K)`-module on `V` and `(σK, σ)` one on a finite-dimensional `W`, both
compatible with the adjoint action of `K = R.maximalCompact` in the Harish-Chandra pair. Let
`∑ⱼ aⱼ ⊗ bⱼ ∈ 𝔤_ℂ ⊗ 𝔤_ℂ` be a symmetric tensor that is invariant under `𝔤_ℂ` and under `Ad(K)`,
for instance the tensor of a Casimir element. Write `Ω_V = ∑ⱼ π(aⱼ) π(bⱼ)` and
`Ω_W = ∑ⱼ σ(aⱼ) σ(bⱼ)` (`casimirOperator`, module `Archimedean.WignerLemma`).

**Theorem** (`eulerPoincare_eq_zero_of_casimirOperator`). If `Ω_V` is the scalar `c` and `c`
is not an eigenvalue of `Ω_W`, then the Euler–Poincaré number `ep(𝔤, K; V ⊗ W)`
(`RealReductiveGroup.eulerPoincare`) is zero.

This is the form of Wigner's lemma used for Euler–Poincaré functions: if the Casimir element
acts on `V` by a scalar that is not one of its eigenvalues on `W`, then `V ⊗ W` has no
`(𝔤, K)`-cohomology. Compare Borel–Wallach, *Continuous cohomology, discrete subgroups, and
representations of reductive groups*, Theorem I.5.3(ii).

## Proof

`Ω_V ⊗ 1 - 1 ⊗ Ω_W` (`casimirDifference`) equals `1 ⊗ (c - Ω_W)` when `Ω_V = c`
(`casimirDifference_eq_lTensor`). Because `c` is not an eigenvalue, `c - Ω_W` is injective on
the finite-dimensional `W`, hence bijective, and so is `1 ⊗ (c - Ω_W)` on `V ⊗ W`. The
equivariant Wigner lemma (`equivariantWigner`, module `Archimedean.EquivariantWignerProof`)
then makes every cohomology group `H^q(𝔤, K; V ⊗ W)` trivial. An alternating sum of zero
dimensions is zero (`eulerPoincare_eq_zero_of_subsingleton`).

## Other declarations

- `eigenvalueFinset T`: the eigenvalues of an endomorphism `T` of a finite-dimensional complex
  space, as a `Finset ℂ`. There are finitely many (`Module.End.finite_hasEigenvalue`).
- `eq_zero_of_not_mem_eigenvalueFinset hc w hw`: if `c ∉ eigenvalueFinset T` and
  `T w = c • w`, then `w = 0`. In this form, "not an eigenvalue" feeds the hypothesis `hW` of
  the theorem.
