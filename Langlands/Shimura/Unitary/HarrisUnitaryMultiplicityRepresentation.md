# The multiplicity representation of the distinguished real factor

Module `Langlands.Shimura.Unitary.HarrisUnitaryMultiplicityRepresentation` in the
namespace `Langlands.Shimura`. Write `G = (harrisArchimedeanInvolution n I d).unitary`,
`K₀,∞ = harrisUnitaryK n I d`, and `K' = harrisFactorComplement n d`. The real factor
at `d ∈ I` has compact subgroup `K₁ = harrisUnitaryK n Unit ()` and complexified
Lie algebra `HarrisUnitaryLieAlgebra n Unit`. The inclusion of that factor commutes
with `K'`. Every element of `G` is a product of an element from the factor at `d`
and an element of `K'`. Every element of `K₀,∞` is such a product with the first
element coming from `K₁`.

The matrix model is defined for all `n : ℕ`. For `n ≥ 1` the group is
`U(n - 1, 1) × ∏_{i ≠ d} U(n)` and `K₁ = U(n - 1) × U(1)`. The factor at `d` is
noncompact for `n ≥ 2`. At `n = 0` the groups are trivial and the Lie algebras are zero.

## Hilbert realization

Let `σ` act on a complex inner product space `E` by bounded operators, and write `V`
for its `K₀,∞`-finite vectors. Let `M` be an irreducible `K'`-subrepresentation of
the coefficient representation `W`. An element `T₀` of `harrisCoefficientHom` is a
`K'`-intertwiner from the complex linear dual `M^*` to `V`.

`harrisCoefficientImageMap` composes `T₀` with the inclusion `V → E`.
Its finite-dimensional range `F = harrisCoefficientImage T₀` is `K'`-stable.
Pulling stable subspaces back along this map and using the irreducibility of
`M^*` shows that `F` has only the zero and full stable subspaces. When `T₀ ≠ 0`,
the same argument applied to the kernel proves injectivity.

For the orthonormal basis `b` of `F` given by `harrisCoefficientImageBasis`,
`harrisCoefficientImageType` is the action of `K'` in this basis. The closed
subspace `harrisMultiplicitySpace` consists of tuples `x = (x_j)` in the finite
Hilbert sum of copies of `E` satisfying
`σ(c) x_j = ∑_i ⟪b_i, σ(c) b_j⟫ x_i` for `c ∈ K'`.
`harrisMultiplicityAction` acts coordinatewise by the included factor at `d`.
For a continuous unitary topologically irreducible `σ` on a Hilbert space, and
nonzero `T₀`, the inherited action is continuous, unitary, and topologically
irreducible by the isotypic multiplicity-space construction.

Given a Lie action `πV` on `V` with the adjoint covariance of the pair at
`K₀,∞`, the restricted Lie action at `d` commutes with the compact factors.
`harrisUnitaryMultiplicityLie` applies it to each coordinate of a `K₁`-finite tuple.
If `πV` differentiates the ambient orbit maps along the tangent curves of the
matrix model, the finite-vector results of `IsotypicMultiplicityFiniteVectors`
give the `(𝔤𝔩_n(ℂ), K₁)`-module property and the derivative identity.
`harrisUnitaryMultiplicityRepresentation` packages these data as a
`ClozelRealPlace.NoncompactRepresentation`.

## Evaluation and cohomology

`harrisUnitaryMultiplicityEval` sends a `K₁`-finite tuple `x` to the map
`φ ↦ ∑_j ⟪b_j, T₀ φ⟫ x_j` from `M^*` to `V`. The tuple equations give
equivariance under `K'`. The coordinate formulas give equivariance under `K₁`
and the Lie action of the factor at `d`, as recorded by
`harrisMultiplicityIntertwiner`.

Choosing a preimage `ψ_j` of each `b_j` under `T₀` recovers `x_j` by evaluating
at `ψ_j`, which proves injectivity. For nonzero `T₀` and irreducible `M`, a
`K'`-intertwiner `S : M^* → V` gives the inverse tuple `(S ψ_j)_j`.
Equivariance of `S` gives the tuple equations and its values are `K₀,∞`-finite,
so the tuple is `K₁`-finite. Expansion in the basis `b` and injectivity of
`T₀` give equality with `S` after evaluation.

`exists_nontrivial_harrisUnitaryTensorCohomology_of_multiplicityTrace` applies
this bijective intertwiner to the trace-to-cohomology theorem of
`HarrisUnitaryEulerPoincareCohomology`. Its hypotheses include the ambient
`(𝔤, K₀,∞)`-module property on `V`, a finite-dimensional coefficient system
`(ξK, ξ)` on `W` with irreducible differential, and a real-place test pair for
the action on the coefficient multiplicity space `Hom_{K'}(M, W)`. A nonzero
trace of the unitary test on `harrisMultiplicityAction T₀` yields nonzero
`H^i(𝔤, K₀,∞; V ⊗ W)` for some `i ≤ 2(n - 1)`.

## Mathematical origin

The realization is the product-group multiplicity construction
`Hom_{K'}(M^*, E)` in orthonormal coordinates on the image of `T₀`.
`IsotypicMultiplicitySpace` supplies the Hilbert-space argument and
`IsotypicMultiplicityFiniteVectors` supplies the finite-vector and Lie actions.
The cohomology application implements the real-place implication used in the
proof of Proposition 4.11(ii) of Clozel, using the Euler–Poincaré trace identity
of Corollaire 3.11 in the form of the test-pair hypothesis.

L. Clozel, *Représentations galoisiennes associées aux représentations
automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), printed pp. 118
and 129–130. Literature source `clozel-1991-selfdual-galois`, SHA-256
`9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
