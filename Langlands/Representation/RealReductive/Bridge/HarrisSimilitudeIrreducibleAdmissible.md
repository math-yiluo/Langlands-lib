# Separability and admissibility of irreducible representations of the Harris group

The module proves two facts about irreducible Hilbert representations. The first holds for
any separable topological group: an irreducible representation acts on a separable space.
The second concerns the Harris similitude group `G = D.rationalInvolution.Points ℝ`, with its
real reductive structure `harrisSimilitude D C`. Let `τ` be an irreducible representation
of `G` that is unitary on the zero group `⁰G` and on which the split component `A` acts
by the inverse of a continuous character `χ_A`. Then `τ` is admissible for the maximal
compact subgroup `K`. Every `g ∈ G` factors as `g = a(g) · g₁`, with split part
`a(g) = scalarPoint σ (scale σ g) ∈ A` and normalized part `g₁ = normalized σ g` in the
norm-one group. Multiplying `τ(g)` by the positive number `|χ_A(a(g))|` gives a
unitary representation. The twist has the same closed invariant subspaces and the same
restriction to `K`, which lies in the norm-one group. Admissibility of irreducible unitary
representations, `RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary`, then
applies to the twist and passes back to `τ`. Twisting by a positive character to reach
the unitary case is a standard reduction.

## Declarations

- `HilbertRepresentation.separableSpace_of_isIrreducible`: a topologically irreducible
  Hilbert representation `π` of a separable topological group acts on a separable space.
  Pick a nonzero vector `v`. Its orbit is the continuous image of the group, hence
  separable, and so is the closure `W` of its linear span. `W` is a closed invariant
  subspace containing `v`, so irreducibility forces `W` to be the whole space.
- `Bridge.harrisSplitPart`: the homomorphism `g ↦ scalarPoint σ (scale σ g)` from `G` to
  the split component of `harrisSimilitude D C`. Membership in the split component is
  `mem_harrisSimilitude_splitComponent`. Multiplicativity follows from `scale_mul`.
  `coe_harrisSplitPart` unfolds it, and `continuous_harrisSplitPart` proves continuity.
- `Bridge.harrisSplitPart_mul_normalized`: `a(g) · normalized σ g = g`, which is
  `scalarPoint_mul_normalized`.
- `Bridge.normalized_mem_zeroGroup`: the normalized part lies in `⁰G`, because the
  norm-one group lies in `⁰G` (`normOne_le_zeroGroup`).
- `Bridge.harrisSplitPart_normOne`: the split part of a norm-one element is trivial, since
  its scale is one (`scale_normOne`).
- `Bridge.harrisTwistFactor`: the positive function `g ↦ ‖χ_A(a(g))‖` on `G`. The lemmas
  `harrisTwistFactor_pos`, `harrisTwistFactor_mul`, `harrisTwistFactor_one` and
  `continuous_harrisTwistFactor` show it is a continuous homomorphism to the positive reals
  when `χ_A` is continuous.
- `Bridge.harrisUnitaryTwist`: the Hilbert representation `g ↦ ‖χ_A(a(g))‖ · τ(g)` on the
  space of `τ`. Its action is continuous because the factor and `τ` are continuous.
- `Bridge.isIrreducible_harrisUnitaryTwist`: the twist of an irreducible representation is
  irreducible. A closed subspace is invariant under the twist exactly when it is invariant
  under `τ`, because the factor is a nonzero scalar.
- `Bridge.isUnitary_harrisUnitaryTwist`: if `τ` is unitary on `⁰G` and every `a` in the
  split component acts by the scalar `χ_A(a)⁻¹`, the twist is unitary on all of `G`.
  Writing `u = χ_A(a(g))`, one has `τ(g) = u⁻¹ τ(g₁)`, and `τ(g₁)` preserves inner
  products. The twisted inner product is therefore `‖u‖² (ū u)⁻¹ ⟪x, y⟫ = ⟪x, y⟫`.
- `Bridge.isAdmissible_of_isIrreducible_isUnitaryOnZeroGroup`: under the hypotheses of the
  previous declaration, an irreducible `τ` is admissible for the maximal compact subgroup
  of `harrisSimilitude D C` (`Archimedean.IsAdmissible`). The maximal compact subgroup lies
  in the norm-one group (`harrisSimilitude_maximalCompact_le_normOne`), where the twist
  factor is one. So the spaces of `K`-intertwiners from each finite-dimensional
  representation into `τ` and into its twist are the same. Those of the twist are
  finite-dimensional by `RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary`.
